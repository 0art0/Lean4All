(* Distributed under the terms of the MIT license. *)

(** * PCUICNestedPositivityMarkerContexts *)

(** Checked declaration telescopes cannot contain an undeclared inductive name.
    The property survives parameter-let expansion and universe instantiation,
    so swapping fresh names fixes the branch contexts used by iota reduction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICAnnotationSkeleton PCUICCases PCUICWeakeningEnvTyp PCUICCompletion PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySpec.
From MetaRocq.PCUIC Require Export PCUICInductiveRenaming PCUICInductiveRenamingFacts.
From MetaRocq.PCUIC Require PCUICGlobalEnv PCUICPositivityReduction PCUICInduction PCUICLiftSubst PCUICClosed PCUICNestedPositivity PCUICPositivitySpecification PCUICUnivSubst PCUICSigmaCalculus PCUICContextSubst PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICCumulativitySpec PCUICWfUniverses PCUICEquality PCUICCaseInstantiation.
From MetaRocq.SafeChecker Require TemplateNestedPositivityReflection PCUICNestedPositivityPlainOccurrence.
From Stdlib Require ssreflect ssrbool Lia.
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound.
From Equations.Prop Require DepElim.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Lemma nested_telescope_occurrence name Γ s t :
 no_ind_occ name (it_mkProd_or_LetIn Γ s t) =
 (test_context (no_ind_occ name) Γ && no_ind_occ name t).
Proof.
 induction Γ as [|d Γ ih] in s,t |- *; [reflexivity|].
 change (no_ind_occ name (it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn d s)
   (mkProd_or_LetIn d s t)) = (test_context (no_ind_occ name) (d::Γ) && no_ind_occ name t)).
 rewrite ih. destruct d as [na [b|] A u]; cbn; unfold test_decl; cbn;
 destruct (test_context (no_ind_occ name) Γ), (no_ind_occ name A), (no_ind_occ name t);
 try destruct (no_ind_occ name b); reflexivity.
Qed.
Section Checked.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma nested_declared_constructor_contexts_fresh name ind md body cd c :
 lookup_env Σ name = None -> declared_constructor Σ (ind,c) md body cd ->
 test_context (no_ind_occ name) md.(ind_params) *
 test_context (no_ind_occ name) cd.(cstr_args).
Proof.
 intros missing declared.
 destruct (on_declared_constructor (wfΣ:=wfΣ) declared) as [[oni onb] [s [selected checked]]].
 destruct declared as [[mind at_body] at_constructor].
 assert (nonempty : md.(ind_bodies) <> []).
 { intro empty. pose proof at_body as found. rewrite empty in found; cbn in found; destruct (inductive_ind ind) in found; discriminate. }
 destruct checked.(on_ctype) as [_ [u [typed _]]].
 pose proof (typing_complete (Σ:=(Σ.1,md.(ind_universes))) wfΣ mind nonempty typed) as completed.
 pose proof (typing_undeclared_inductive_absent (Σ:=(Σ.1,md.(ind_universes)))
   name [] _ _ wfΣ missing completed) as absent.
 change (is_true (no_ind_occ name cd.(cstr_type))) in absent.
 rewrite checked.(cstr_eq), !nested_telescope_occurrence in absent.
 apply andb_and in absent as [parameters absent].
 apply andb_and in absent as [arguments _]. now split.
Qed.
Lemma nested_declared_inductive_contexts_fresh name ind md body :
 lookup_env Σ name = None -> declared_inductive Σ ind md body ->
 test_context (no_ind_occ name) md.(ind_params) *
 test_context (no_ind_occ name) body.(ind_indices).
Proof.
 intros missing declared. destruct (on_declared_inductive (wfΣ:=wfΣ) declared) as [oni onb].
 destruct onb.(onArity) as [_ [s [typed _]]].
 pose proof (typing_undeclared_inductive_absent (Σ:=(Σ.1,md.(ind_universes)))
   name [] _ _ wfΣ missing typed) as absent.
 change (is_true (no_ind_occ name body.(ind_type))) in absent.
 rewrite onb.(ind_arity_eq), !nested_telescope_occurrence in absent.
 apply andb_and in absent as [parameters absent].
 apply andb_and in absent as [indices _]. now split.
Qed.
End Checked.
Lemma nested_extended_subst_absent name Γ k :
 test_context (no_ind_occ name) Γ -> All (fun occurrence_term => Box (no_ind_occ name occurrence_term)) (extended_subst Γ k).
Proof.
 induction Γ as [|[na [b|] A s] Γ ih] in k |- *; cbn; intro absent; [constructor| |];
 apply andb_and in absent as [tail head];
 unfold test_decl in head; cbn in head.
 - apply andb_and in head as [body domain]. constructor; [|now apply ih].
   constructor. apply no_ind_occ_subst; [apply All_box_forallb; now apply ih|]. now rewrite no_ind_occ_lift.
 - constructor; [constructor; reflexivity|now apply ih].
Qed.

Lemma nested_fold_context_absent name (F : nat -> term -> term) (Γ : context) :
 (forall k t, no_ind_occ name t -> no_ind_occ name (F k t)) ->
 test_context (no_ind_occ name) Γ ->
 test_context (no_ind_occ name) (fold_context_k F Γ).
Proof.
 intros preserves. induction Γ as [|[na [b|] A s] Γ ih]; intro absent;
 [reflexivity| |]; rewrite fold_context_k_snoc0; cbn in *;
 apply andb_and in absent as [tail head]; apply andb_and; split; try now apply ih;
 unfold test_decl, map_decl in *; cbn in *.
 - apply andb_and in head as [body typ]. apply andb_and; split; now apply preserves.
 - now apply preserves.
Qed.
Lemma nested_expand_context_absent name params Γ :
 test_context (no_ind_occ name) params -> test_context (no_ind_occ name) Γ ->
 test_context (no_ind_occ name) (expand_lets_ctx params Γ).
Proof.
 intros parameters source. unfold expand_lets_ctx, expand_lets_k_ctx, subst_context.
 apply nested_fold_context_absent.
 - intros k t absent. apply no_ind_occ_subst; [|exact absent].
   apply All_box_forallb. now apply nested_extended_subst_absent.
 - unfold lift_context. apply nested_fold_context_absent; [|exact source].
   intros k t absent. now rewrite no_ind_occ_lift.
Qed.
Lemma nested_instance_context_absent name u (Γ : context) :
 test_context (no_ind_occ name) Γ ->
 test_context (no_ind_occ name) (subst_instance u Γ).
Proof.
 induction Γ as [|d Γ ih]; intro absent; [reflexivity|].
 change (is_true (test_context (no_ind_occ name) Γ@[u] &&
   test_decl (no_ind_occ name) (map_decl_su (subst_instance u) (subst_instance u) d))).
 apply andb_and in absent as [tail head]. apply andb_and; split; [exact (ih tail)|].
 destruct d as [na [b|] A s]; unfold test_decl, map_decl_su in *; cbn in *;
 now rewrite !no_ind_occ_subst_instance.
Qed.

Import PCUICNestedPositivitySpec.
Lemma nested_swap_context_fresh left right (Γ : context) :
 test_context (no_ind_occ left) Γ -> test_context (no_ind_occ right) Γ ->
 skeleton_context (map_context (nested_map_names (nested_swap_name left right)) Γ) = skeleton_context Γ.
Proof.
 induction Γ as [|[na [b|] A s] Γ ih]; intros hl hr; [reflexivity| |];
 apply andb_and in hl as [lt lh]; apply andb_and in hr as [rt rh];
 unfold test_decl in lh,rh; cbn in lh,rh;
 unfold skeleton_context, map_context in *; cbn;
 unfold map_decl in *; cbn; rewrite (ih lt rt).
 - apply andb_and in lh as [lb la]; apply andb_and in rh as [rb ra].
   now rewrite (nested_swap_fresh_skeleton left right b lb rb),
     (nested_swap_fresh_skeleton left right A la ra).
 - now rewrite (nested_swap_fresh_skeleton left right A lh rh).
Qed.
Lemma nested_swap_context_fresh_erasure left right (Γ : context) :
 test_context (no_ind_occ left) Γ -> test_context (no_ind_occ right) Γ ->
 All2 body_erasure (map_context (nested_map_names (nested_swap_name left right)) Γ) Γ.
Proof.
 induction Γ as [|[na [b|] A s] Γ ih]; intros hl hr; [constructor| |];
 apply andb_and in hl as [lt lh]; apply andb_and in hr as [rt rh];
 unfold test_decl in lh,rh; cbn in lh,rh; constructor; auto; unfold body_erasure; cbn; [|exact I].
 apply andb_and in lh as [lb la]; apply andb_and in rh as [rb ra].
 now apply nested_swap_fresh_erasure.
Qed.
Section BranchFreshness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma nested_fresh_swap_branch_context left right ind md body cd c u :
 lookup_env Σ left = None -> lookup_env Σ right = None ->
 declared_constructor Σ (ind,c) md body cd ->
 All2 body_erasure (map_context (nested_map_names (nested_swap_name left right))
   (subst_instance u (cstr_branch_context ind md cd)))
 (subst_instance u (cstr_branch_context ind md cd)).
Proof.
 intros hl hr declared. apply nested_swap_context_fresh_erasure;
 apply nested_instance_context_absent; unfold cstr_branch_context;
 apply nested_expand_context_absent.
 - exact (fst (nested_declared_constructor_contexts_fresh wfΣ _ _ _ _ _ _ hl declared)).
 - exact (snd (nested_declared_constructor_contexts_fresh wfΣ _ _ _ _ _ _ hl declared)).
 - exact (fst (nested_declared_constructor_contexts_fresh wfΣ _ _ _ _ _ _ hr declared)).
 - exact (snd (nested_declared_constructor_contexts_fresh wfΣ _ _ _ _ _ _ hr declared)).
Qed.
End BranchFreshness.

Section IndexFreshness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma nested_fresh_swap_index_context left right ind md body u :
 lookup_env Σ left = None -> lookup_env Σ right = None ->
 declared_inductive Σ ind md body ->
 skeleton_context (map_context (nested_map_names (nested_swap_name left right))
   (subst_instance u (expand_lets_ctx md.(ind_params) body.(ind_indices)))) =
 skeleton_context (subst_instance u (expand_lets_ctx md.(ind_params) body.(ind_indices))).
Proof.
 intros hl hr declared. apply nested_swap_context_fresh;
 apply nested_instance_context_absent; apply nested_expand_context_absent.
 - exact (fst (nested_declared_inductive_contexts_fresh wfΣ _ _ _ _ hl declared)).
 - exact (snd (nested_declared_inductive_contexts_fresh wfΣ _ _ _ _ hl declared)).
 - exact (fst (nested_declared_inductive_contexts_fresh wfΣ _ _ _ _ hr declared)).
 - exact (snd (nested_declared_inductive_contexts_fresh wfΣ _ _ _ _ hr declared)).
Qed.
End IndexFreshness.

(** * PCUICNestedPositivityAbsenceReduction *)

(** Selected reduction preserves recursive-block absence in symbolic terms.
    Declaration well-formedness supplies the facts needed by unfolding and iota;
    no typing judgment for the reduced term is assumed. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICCases PCUICTyping PCUICGlobalEnv PCUICGuardSpecification PCUICPositivityReduction.
Import PCUICNestedPositivitySpec.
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
Lemma nested_no_ind_occ_up_at kn X s' g : no_ind_occ kn (up_at X s' g) = no_ind_occ kn g.
Proof. destruct X; reflexivity. Qed.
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
 |p u pars s c c' step ih
 |T s' g0 g' step ih
 |na sA sB A B T na' sA' sB' A' B' s s' g0 a core concl value
 |na sA sB A B T s' g0 a unpush value
 |ci p T s' c brs md idecl lookup relevant value
 |p u pars s0 T s' c value
 |defs idx pre a suffix T s' x narg fn fixrel unfolds count harg value
 |T s' s1 s2 g
 |na sA sB A B T na' sA' sB' A' B' s s' f a core concl value]; intro valid.
 - cbn in valid |- *. apply andb_and in valid as [lambda argument]. apply andb_and in lambda as [domain body].
   apply no_ind_occ_subst; [cbn; now rewrite argument|exact body].
 - cbn in valid |- *. apply andb_and in valid as [definition body]. apply andb_and in definition as [value typ].
   apply no_ind_occ_subst; [cbn; now rewrite value|exact body].
 - rewrite no_ind_occ_subst_instance. eapply declared_constant_body_fresh_absent; [exact wfΣ| | |exact has_body].
   + now apply fresh_global_iff_lookup_global_None.
   + now apply declared_constant_from_gen.
 - cbn in valid. apply andb_and in valid as [main branches].
   apply andb_and in main as [predicate scrutinee]. apply andb_and in predicate as [parameters return_type].
   apply andb_and in parameters as [foreign indices].
   apply andb_and in foreign as [foreign parameters]. apply andb_and in scrutinee as [head arguments].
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
 - cbn in valid |- *. now apply ih.
 - rewrite nested_no_ind_occ_up_at. cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - rewrite nested_absent_spine in valid |- *. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rewrite forallb_app in arguments |- *. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; [|exact suffix_valid].
   rewrite harg in argument. exact argument.
 - cbn in valid |- *. exact valid.
 - rewrite nested_no_ind_occ_up_at. cbn in valid |- *. exact valid.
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

(** * PCUICNestedPositivityMarkerReduction *)

(** Positivity reduction is equivariant, modulo annotation caches, under a
    permutation of two undeclared inductive names. The environment obligations
    are derived from checked declarations rather than postulated. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICCases PCUICClosed PCUICTyping PCUICGuardSpecification PCUICGlobalEnv PCUICAnnotationSkeleton PCUICPositivityReduction.
Import PCUICNestedPositivitySpec.
Local Open Scope type_scope.

(* [nested_map_annot] moved to [PCUICInductiveRenamingFacts]. *)
(* [nested_map_def] is defined in [PCUICInductiveRenaming]. *)
(* [nested_map_names_mkApps] moved to [PCUICInductiveRenamingFacts]. *)
Lemma nested_map_names_fix_subst f defs :
 map (nested_map_names f) (fix_subst defs) = fix_subst (map (nested_map_def f) defs).
Proof.
 unfold fix_subst. rewrite length_map. generalize #|defs| as n.
 induction n; cbn; [reflexivity|]. now rewrite IHn.
Qed.
Lemma nested_map_names_cofix_subst f defs :
 map (nested_map_names f) (cofix_subst defs) = cofix_subst (map (nested_map_def f) defs).
Proof.
 unfold cofix_subst. rewrite length_map. generalize #|defs| as n.
 induction n; cbn; [reflexivity|]. now rewrite IHn.
Qed.
Lemma nested_map_names_unfold_fix f defs idx narg body :
 unfold_fix defs idx = Some (narg,body) ->
 unfold_fix (map (nested_map_def f) defs) idx = Some (narg,nested_map_names f body).
Proof.
 unfold unfold_fix. rewrite nth_error_map.
 destruct (nth_error defs idx) as [d|]; [|discriminate].
 intro same. injection same as <- <-. cbn.
 now rewrite nested_map_names_subst, nested_map_names_fix_subst.
Qed.
Lemma nested_map_names_unfold_cofix f defs idx narg body :
 unfold_cofix defs idx = Some (narg,body) ->
 unfold_cofix (map (nested_map_def f) defs) idx = Some (narg,nested_map_names f body).
Proof.
 unfold unfold_cofix. rewrite nth_error_map.
 destruct (nth_error defs idx) as [d|]; [|discriminate].
 intro same. injection same as <- <-. cbn.
 now rewrite nested_map_names_subst, nested_map_names_cofix_subst.
Qed.
Lemma nested_map_names_telescope_binder f t k :
 telescope_binder k (nested_map_names f t) = telescope_binder k t.
Proof. induction t in k |- *; cbn; try reflexivity.
 all: first [ apply IHt | destruct k; cbn; [reflexivity|apply IHt2] | apply IHt3 | apply IHt2 ].
Qed.
Lemma nested_map_names_fix_relevance f defs idx :
 fix_recursive_relevance (map (nested_map_def f) defs) idx = fix_recursive_relevance defs idx.
Proof.
 unfold fix_recursive_relevance. rewrite nth_error_map.
 destruct (nth_error defs idx) as [d|]; cbn; [|reflexivity].
 now rewrite nested_map_names_telescope_binder.
Qed.
Lemma nested_map_names_is_constructor f t :
 isConstruct_app (nested_map_names f t) = isConstruct_app t.
Proof. destruct t; reflexivity. Qed.
Lemma nested_map_names_constructor_argument f n args :
 is_constructor n (map (nested_map_names f) args) = is_constructor n args.
Proof.
 unfold is_constructor. rewrite nth_error_map.
 destruct (nth_error args n) as [t|]; cbn; [|reflexivity].
 apply nested_map_names_is_constructor.
Qed.
(* [nested_map_names_isApp] moved to [PCUICInductiveRenamingFacts]. *)
(* [nested_map_names_decompose] moved to [PCUICInductiveRenamingFacts]. *)
Lemma nested_map_names_fix_spine f t : fix_spine (nested_map_names f t) = fix_spine t.
Proof. unfold fix_spine. rewrite nested_map_names_decompose; cbn.
 destruct (fst (decompose_app t)); reflexivity. Qed.

(** The value predicates of the arity lift rules under a map of terms that
    keeps the head shapes they read. *)
Section ValueMap.
Context (g : term -> term).
Hypothesis g_upA : forall T s' f, ∑ T' r', g (tUpA T s' f) = tUpA T' r' (g f).
Hypothesis g_lambda : forall na sA sB A B b,
 ∑ na' sA' sB' A' B' b', g (tLambda na sA sB A B b) = tLambda na' sA' sB' A' B' b'.
Hypothesis g_fix : forall mfix idx args d, nth_error mfix idx = Some d ->
 ∑ mfix' args' d', (g (mkApps (tFix mfix idx) args) = mkApps (tFix mfix' idx) args') *
   ((nth_error mfix' idx = Some d') * ((d'.(rarg) = d.(rarg)) * (#|args'| = #|args|))).
Hypothesis g_cofix : forall mfix idx args,
 ∑ mfix' args', g (mkApps (tCoFix mfix idx) args) = mkApps (tCoFix mfix' idx) args'.
Hypothesis g_construct : forall ind k u args,
 ∑ ind' u' args', g (tConstruct ind k u args) = tConstruct ind' k u' args'.

Lemma value_map_lift t : pos_lift_value t = true -> pos_lift_value (g t) = true.
Proof using g_upA g_lambda g_fix g_cofix g_construct.
 induction t; intro v;
 first
 [ destruct (pos_lift_value_fix_inv _ v I) as [mfix0 [idx0 [args0 [d0 [[shape nth] short]]]]];
   rewrite shape; destruct (g_fix mfix0 idx0 args0 d0 nth) as [mfix1 [args1 [d1 [image [nth1 [same len]]]]]];
   rewrite image, pos_lift_value_fix, nth1; apply Nat.leb_le; rewrite len, same; exact short
 | match goal with |- pos_lift_value (g (tLambda ?na ?sA ?sB ?A ?B ?b)) = true =>
     destruct (g_lambda na sA sB A B b) as [na1 [sA1 [sB1 [A1 [B1 [b1 image]]]]]];
     rewrite image; reflexivity end
 | match goal with |- pos_lift_value (g (tUpA ?T ?s ?x)) = true =>
     destruct (g_upA T s x) as [T1 [r1 image]]; rewrite image;
     cbn [pos_lift_value] in v |- *; auto end ].
Qed.

Lemma value_map_cofix t : pos_cofix_value t = true -> pos_cofix_value (g t) = true.
Proof using g_upA g_lambda g_fix g_cofix g_construct.
 induction t; intro v;
 first
 [ destruct (pos_cofix_value_cases _ v) as [hc|[T0 [r0 [f0 [shape v0]]]]]; [|discriminate shape];
   destruct (head_cofix_inv _ hc) as [mfix0 [idx0 [args0 shape]]];
   rewrite shape; destruct (g_cofix mfix0 idx0 args0) as [mfix1 [args1 image]];
   rewrite image; apply pos_cofix_value_head; unfold PCUICNormalSyntax.head_cofix; rewrite head_mkApps; reflexivity
 | match goal with |- pos_cofix_value (g (tUpA ?T ?s ?x)) = true =>
     destruct (g_upA T s x) as [T1 [r1 image]]; rewrite image;
     cbn [pos_cofix_value] in v |- *; auto end ].
Qed.

Lemma value_map_elim t : pos_elim_value t = true -> pos_elim_value (g t) = true.
Proof using g_upA g_lambda g_fix g_cofix g_construct.
 induction t; intro v;
 first
 [ apply pos_cofix_elim_value; refine (value_map_cofix _ _); exact v
 | match goal with |- pos_elim_value (g (tConstruct ?i ?k ?u ?args)) = true =>
     destruct (g_construct i k u args) as [i1 [u1 [args1 image]]]; rewrite image; reflexivity end
 | match goal with |- pos_elim_value (g (tUpA ?T ?s ?x)) = true =>
     destruct (g_upA T s x) as [T1 [r1 image]]; rewrite image;
     cbn [pos_elim_value] in v |- *; auto end ].
Qed.

Lemma value_map_drop t :
 pos_lift_value t || pos_cofix_value t = true -> pos_lift_value (g t) || pos_cofix_value (g t) = true.
Proof using g_upA g_lambda g_fix g_cofix g_construct.
 intro v. apply Bool.orb_true_intro.
 destruct (Bool.orb_prop _ _ v) as [h|h]; [left; now apply value_map_lift|right; now apply value_map_cofix].
Qed.
End ValueMap.

Section NamesValues.
Context (f : kername -> kername).
Lemma nested_map_names_upA_shape T s' x :
 ∑ T' r', nested_map_names f (tUpA T s' x) = tUpA T' r' (nested_map_names f x).
Proof. do 2 eexists. reflexivity. Qed.
Lemma nested_map_names_lambda_shape na sA sB A B b :
 ∑ na' sA' sB' A' B' b', nested_map_names f (tLambda na sA sB A B b) = tLambda na' sA' sB' A' B' b'.
Proof. do 6 eexists. reflexivity. Qed.
Lemma nested_map_names_fix_shape mfix idx args d : nth_error mfix idx = Some d ->
 ∑ mfix' args' d', (nested_map_names f (mkApps (tFix mfix idx) args) = mkApps (tFix mfix' idx) args') *
   ((nth_error mfix' idx = Some d') * ((d'.(rarg) = d.(rarg)) * (#|args'| = #|args|))).
Proof.
 intro nth. rewrite nested_map_names_mkApps. cbn.
 eexists _, _, _. split; [reflexivity|]. split; [rewrite nth_error_map, nth; reflexivity|].
 split; [reflexivity|now rewrite length_map].
Qed.
Lemma nested_map_names_cofix_shape mfix idx args :
 ∑ mfix' args', nested_map_names f (mkApps (tCoFix mfix idx) args) = mkApps (tCoFix mfix' idx) args'.
Proof. rewrite nested_map_names_mkApps. cbn. do 2 eexists. reflexivity. Qed.
Lemma nested_map_names_construct_shape ind k u args :
 ∑ ind' u' args', nested_map_names f (tConstruct ind k u args) = tConstruct ind' k u' args'.
Proof. do 3 eexists. reflexivity. Qed.

Lemma nested_map_names_pos_lift_value t :
 pos_lift_value t = true -> pos_lift_value (nested_map_names f t) = true.
Proof.
 exact (value_map_lift _ nested_map_names_upA_shape nested_map_names_lambda_shape
   nested_map_names_fix_shape nested_map_names_cofix_shape nested_map_names_construct_shape t).
Qed.
Lemma nested_map_names_pos_cofix_value t :
 pos_cofix_value t = true -> pos_cofix_value (nested_map_names f t) = true.
Proof.
 exact (value_map_cofix _ nested_map_names_upA_shape nested_map_names_lambda_shape
   nested_map_names_fix_shape nested_map_names_cofix_shape nested_map_names_construct_shape t).
Qed.
Lemma nested_map_names_pos_elim_value t :
 pos_elim_value t = true -> pos_elim_value (nested_map_names f t) = true.
Proof.
 exact (value_map_elim _ nested_map_names_upA_shape nested_map_names_lambda_shape
   nested_map_names_fix_shape nested_map_names_cofix_shape nested_map_names_construct_shape t).
Qed.
Lemma nested_map_names_pos_drop_value t :
 pos_lift_value t || pos_cofix_value t = true ->
 pos_lift_value (nested_map_names f t) || pos_cofix_value (nested_map_names f t) = true.
Proof.
 exact (value_map_drop _ nested_map_names_upA_shape nested_map_names_lambda_shape
   nested_map_names_fix_shape nested_map_names_cofix_shape nested_map_names_construct_shape t).
Qed.
Lemma nested_map_names_arity_core T :
 arity_core (nested_map_names f T) = nested_map_names f (arity_core T).
Proof.
 induction T; cbn [nested_map_names arity_core]; first [reflexivity | assumption | f_equal; assumption].
Qed.
Lemma nested_map_names_arity_concl T : arity_concl (nested_map_names f T) = arity_concl T.
Proof. induction T; cbn [nested_map_names arity_concl]; first [reflexivity | assumption]. Qed.
Lemma nested_map_names_up_at X s' x :
 nested_map_names f (up_at X s' x) = up_at (nested_map_names f X) s' (nested_map_names f x).
Proof. destruct X; reflexivity. Qed.
Lemma nested_map_names_arity_pushable T : arity_pushable (nested_map_names f T) = arity_pushable T.
Proof. exact (arity_shape_pushable _ _ (arity_shape_map_names f T)). Qed.
End NamesValues.

Section FreshPrefix.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma nested_fresh_swap_typed left right Γ t T :
 lookup_env Σ left = None -> lookup_env Σ right = None -> typing Σ Γ t T ->
 same_computational_annotations (nested_map_names (nested_swap_name left right) t) t.
Proof.
 intros left_missing right_missing typed. apply nested_swap_fresh_skeleton;
 eapply typing_undeclared_inductive_absent; eassumption.
Qed.
End FreshPrefix.

Section FreshBodies.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma nested_fresh_swap_constant left right c decl body :
 lookup_env Σ left = None -> lookup_env Σ right = None ->
 lookup_env Σ c = Some (ConstantDecl decl) -> decl.(cst_body) = Some body ->
 same_computational_annotations (nested_map_names (nested_swap_name left right) body) body.
Proof.
 intros lm rm found value. apply nested_swap_fresh_skeleton;
 eapply declared_constant_body_fresh_absent; [exact wfΣ| | |exact value|exact wfΣ| | |exact value].
 - now apply fresh_global_iff_lookup_global_None.
 - now apply declared_constant_from_gen.
 - now apply fresh_global_iff_lookup_global_None.
 - now apply declared_constant_from_gen.
Qed.
End FreshBodies.

(* [nested_map_names_context_count] moved to [PCUICInductiveRenamingFacts]. *)
(* [nested_map_names_extended_subst] moved to [PCUICInductiveRenamingFacts]. *)
(* [nested_map_names_expand_lets] moved to [PCUICInductiveRenamingFacts]. *)
(* [nested_map_names_subst_context] moved to [PCUICInductiveRenamingFacts]. *)
(* [nested_map_names_instance_context] moved to [PCUICInductiveRenamingFacts]. *)

(* [nested_map_predicate] moved to [PCUICInductiveRenamingFacts]. *)
(* [nested_map_branch] moved to [PCUICInductiveRenamingFacts]. *)
Lemma nested_map_names_iota f ind md cd npar p args br
 (fixed : skeleton_context (map_context (nested_map_names f)
     (subst_instance p.(puinst) (cstr_branch_context ind md cd))) =
   skeleton_context (subst_instance p.(puinst) (cstr_branch_context ind md cd))) :
 annotation_skeleton (positivity_iota_red ind md cd npar
   (nested_map_predicate f p) (map (nested_map_names f) args) (nested_map_branch f br)) =
 annotation_skeleton (nested_map_names f (positivity_iota_red ind md cd npar p args br)).
Proof.
 unfold positivity_iota_red, pre_case_branch_context_gen, inst_case_context.
 cbn [nested_map_predicate nested_map_branch].
 rewrite nested_map_names_subst, nested_map_names_expand_lets,
   nested_map_names_subst_context.
 rewrite !annotation_skeleton_subst, !skeleton_expand_lets, !skeleton_subst_context.
 rewrite fixed. unfold nested_map_predicate, nested_map_branch; cbn.
 now rewrite !map_rev, !map_skipn, !map_map.
Qed.

Lemma nested_map_annot_arguments f args :
 map aa_arg (map (nested_map_annot f) args) = map (nested_map_names f) (map aa_arg args).
Proof. now rewrite !map_map. Qed.
Lemma nested_map_names_iota_erasure f ind md cd npar p args br
 (fixed : All2 body_erasure (map_context (nested_map_names f)
     (subst_instance p.(puinst) (cstr_branch_context ind md cd)))
   (subst_instance p.(puinst) (cstr_branch_context ind md cd))) :
 lift_erasure (nested_map_names f (positivity_iota_red ind md cd npar p args br))
   (positivity_iota_red ind md cd npar
   (nested_map_predicate f p) (map (nested_map_names f) args) (nested_map_branch f br)).
Proof.
 unfold positivity_iota_red, pre_case_branch_context_gen, inst_case_context.
 rewrite nested_map_names_subst, nested_map_names_expand_lets,
   nested_map_names_subst_context.
 cbn [nested_map_predicate nested_map_branch pparams puinst bbody].
 rewrite map_rev, map_skipn, map_rev.
 apply lift_erasure_subst; [apply All2_refl; intros; apply lift_erasure_refl|].
 apply lift_erasure_expand_lets; [|apply lift_erasure_refl].
 apply lift_erasure_subst_context; [apply All2_refl; intros; apply lift_erasure_refl|exact fixed].
Qed.

Section ReductionMap.
Context {cf : checker_flags} (Σ : global_env_ext) (f : kername -> kername).
Hypothesis constants_fixed : forall c decl body u,
 lookup_env Σ c = Some (ConstantDecl decl) -> decl.(cst_body) = Some body ->
 lift_erasure (nested_map_names f body@[u]) body@[u].
Hypothesis inductives_fixed : forall ind md body,
 lookup_inductive Σ ind = Some (md,body) -> nested_map_inductive f ind = ind.
Hypothesis branches_fixed : forall ind md body c cd u,
 lookup_inductive Σ ind = Some (md,body) -> nth_error body.(ind_ctors) c = Some cd ->
 All2 body_erasure (map_context (nested_map_names f)
   (subst_instance u (cstr_branch_context ind md cd)))
 (subst_instance u (cstr_branch_context ind md cd)).
Theorem nested_map_names_step Γ t result :
 positivity_step Σ Γ t result ->
 ∑ next, positivity_step Σ Γ (nested_map_names f t) next *
   lift_erasure (nested_map_names f result) next.
Proof.
 induction 1 as [na sA sB A B na' sA' sB' A' B' b a
    |na sB b B t T
    |c decl body u lookup has_body bodyclosed
    |ci k u args p brs br md body cd lookup relevant ctor branch count params closed binders
    |p u pars s defs idx args narg fn unfolds
    |p u pars s args u' arg found
    |defs idx args narg fn fixrel unfolds constructor
    |defs idx pre a suffix a' narg fn fixrel unfolds count step ih
    |na sA sB A B s s' g' a
    |ci p s s' c brs md body lookup relevant
    |p u pars s0 s s' c
    |defs idx pre a suffix s s' x narg fn fixrel unfolds count harg
    |na sA sB A B head head' a notfix step ih
    |ci p c c' brs md body lookup relevant step ih
    |p u pars s c c' step ih
    |T s' g0 g' step ih
    |na sA sB A B T na' sA' sB' A' B' s s' g0 a core concl value
    |na sA sB A B T s' g0 a unpush value
    |ci p T s' c brs md idecl lookup relevant value
    |p u pars s0 T s' c value
    |defs idx pre a suffix T s' x narg fn fixrel unfolds count harg value
    |T s' s1 s2 g
    |na sA sB A B T na' sA' sB' A' B' s s' g0 a core concl value].
 - cbn. eexists. split; [apply pos_beta|]. unfold subst1.
   rewrite nested_map_names_subst. apply lift_erasure_refl.
 - cbn. eexists. split; [apply pos_zeta|]. unfold subst1.
   rewrite nested_map_names_subst. apply lift_erasure_refl.
 - cbn. exists body@[u]. split; [eapply pos_delta; eassumption|].
   now apply (constants_fixed c decl body u lookup has_body).
 - destruct ci as [ind npar rel]; cbn in *.
   pose proof (inductives_fixed _ _ _ lookup) as head.
   cbn. rewrite head. eexists. split.
   + eapply pos_iota with (br := nested_map_branch f br); try eassumption; cbn.
     * now rewrite nth_error_map, branch.
     * now rewrite length_map.
     * now rewrite length_map.
     * now rewrite map_context_length.
   + apply nested_map_names_iota_erasure. now apply (branches_fixed _ _ _ k _ _ lookup ctor).
 - cbn. rewrite nested_map_names_mkApps. cbn.
   eexists. split; [eapply pos_cofix_proj; now apply nested_map_names_unfold_cofix|].
   cbn. rewrite nested_map_names_mkApps. apply lift_erasure_refl.
 - cbn. exists (nested_map_names f arg). split; [|apply lift_erasure_refl].
   apply pos_proj. cbn. now rewrite nth_error_map, found.
 - rewrite !nested_map_names_mkApps. cbn.
   eexists. split.
   + eapply pos_fix; [exact (eq_trans (nested_map_names_fix_relevance f defs idx) fixrel)|now apply nested_map_names_unfold_fix|].
     rewrite nested_map_annot_arguments.
     now rewrite nested_map_names_constructor_argument.
   + apply lift_erasure_refl.
 - destruct ih as [next [reduces same]]. rewrite !nested_map_names_mkApps. cbn.
   rewrite map_app; cbn. eexists. split.
   + eapply pos_fix_arg; [exact (eq_trans (nested_map_names_fix_relevance f defs idx) fixrel)|now apply nested_map_names_unfold_fix| |exact reduces].
     now rewrite length_map.
   + apply lift_erasure_mkApps; [apply lift_erasure_refl|].
     rewrite map_app. apply All2_app; [apply All2_refl; intros; apply lift_erasure_refl|].
     constructor; [exact same|apply All2_refl; intros; apply lift_erasure_refl].
 - cbn. eexists. split; [apply pos_up_app|apply lift_erasure_refl].
 - cbn. eexists. split; [eapply pos_up_case; [now rewrite (inductives_fixed _ _ _ lookup)|exact relevant]|apply lift_erasure_refl].
 - cbn. eexists. split; [apply pos_up_proj|apply lift_erasure_refl].
 - destruct a as [an asd asc ad ac aarg]; cbn in harg; subst aarg.
   rewrite !nested_map_names_mkApps. cbn.
   rewrite map_app; cbn. eexists. split.
   + eapply pos_up_fix_arg; [exact (eq_trans (nested_map_names_fix_relevance f defs idx) fixrel)|now apply nested_map_names_unfold_fix|now rewrite length_map|].
     reflexivity.
   + rewrite map_app. cbn. apply lift_erasure_refl.
 - destruct ih as [next [reduces same]]. cbn. eexists. split.
   + apply pos_step_app; [now rewrite nested_map_names_fix_spine|exact reduces].
   + cbn. constructor; [exact same|apply lift_erasure_refl].
 - destruct ih as [next [reduces same]]. cbn. eexists. split.
   + eapply pos_step_case; [now rewrite (inductives_fixed _ _ _ lookup)|exact relevant|exact reduces].
   + cbn. apply le_case; cbn; auto using lift_erasure_refl.
     all: apply All2_refl; intros; first [apply lift_erasure_refl|split; [reflexivity|apply lift_erasure_refl]].
 - destruct ih as [next [reduces same]]. cbn. eexists. split; [now apply pos_step_proj|].
   cbn. constructor. exact same.
 - destruct ih as [next [reduces same]]. cbn. eexists. split; [apply pos_step_upA; exact reduces|].
   apply le_upA; [apply arity_shape_refl|exact same].
 - cbn. eexists. split.
   + eapply pos_upA_beta.
     * exact (eq_trans (nested_map_names_arity_core f T) (f_equal (nested_map_names f) core)).
     * exact (eq_trans (nested_map_names_arity_concl f B') concl).
     * exact (nested_map_names_pos_lift_value f _ value).
   + rewrite nested_map_names_up_at. unfold subst1. rewrite nested_map_names_subst. apply lift_erasure_refl.
 - cbn. eexists. split; [|apply lift_erasure_refl]. apply pos_upA_app.
   + exact (eq_trans (nested_map_names_arity_pushable f T) unpush).
   + exact (nested_map_names_pos_drop_value f _ value).
 - cbn. eexists. split; [|apply lift_erasure_refl].
   eapply pos_upA_case; [now rewrite (inductives_fixed _ _ _ lookup)|exact relevant|].
   exact (nested_map_names_pos_elim_value f _ value).
 - cbn. eexists. split; [|apply lift_erasure_refl].
   apply pos_upA_proj. exact (nested_map_names_pos_elim_value f _ value).
 - destruct a as [an asd asc ad ac aarg]; cbn in harg; subst aarg.
   rewrite !nested_map_names_mkApps. cbn.
   rewrite map_app; cbn. eexists. split.
   + eapply pos_upA_fix_arg; [exact (eq_trans (nested_map_names_fix_relevance f defs idx) fixrel)|now apply nested_map_names_unfold_fix|now rewrite length_map|reflexivity|].
     exact (nested_map_names_pos_elim_value f _ value).
   + rewrite map_app. cbn. apply lift_erasure_refl.
 - cbn. eexists. split; [apply pos_upA_up|apply lift_erasure_refl].
 - cbn. eexists. split.
   + eapply pos_upA_cofix.
     * exact (eq_trans (nested_map_names_arity_core f T) (f_equal (nested_map_names f) core)).
     * exact (eq_trans (nested_map_names_arity_concl f B') concl).
     * exact (nested_map_names_pos_cofix_value f _ value).
   + rewrite nested_map_names_up_at. unfold subst1. rewrite nested_map_names_subst. apply lift_erasure_refl.
Qed.
Theorem nested_map_names_reduction Γ t result :
 positivity_reduction Σ Γ t result ->
 ∑ next, positivity_reduction Σ Γ (nested_map_names f t) next *
   lift_erasure (nested_map_names f result) next.
Proof.
 induction 1 as [t|t middle result step reduces ih].
 - exists (nested_map_names f t). split; [apply pos_red_refl|apply lift_erasure_refl].
 - destruct (nested_map_names_step _ _ _ step) as [first [head same]].
   destruct ih as [last [tail equal]].
   destruct (lift_erasure_reduction_simulation Σ Γ Γ _ _ first tail same) as [final [rest final_same]].
   exists final. split; [econstructor; eassumption|].
   eapply lift_erasure_trans; eassumption.
Qed.
End ReductionMap.

Section FreshReduction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Variables left right : kername.
Hypothesis left_missing : lookup_env Σ left = None.
Hypothesis right_missing : lookup_env Σ right = None.
Lemma nested_fresh_swap_constant_instance c decl body u :
 lookup_env Σ c = Some (ConstantDecl decl) -> decl.(cst_body) = Some body ->
 lift_erasure
   (nested_map_names (nested_swap_name left right) body@[u]) body@[u].
Proof.
 intros found value. apply nested_swap_fresh_erasure; rewrite no_ind_occ_subst_instance;
 eapply declared_constant_body_fresh_absent; [exact wfΣ| | |exact value|exact wfΣ| | |exact value].
 - now apply fresh_global_iff_lookup_global_None.
 - now apply declared_constant_from_gen.
 - now apply fresh_global_iff_lookup_global_None.
 - now apply declared_constant_from_gen.
Qed.
Lemma nested_fresh_swap_declared_head ind md body :
 lookup_inductive Σ ind = Some (md,body) ->
 nested_map_inductive (nested_swap_name left right) ind = ind.
Proof.
 intro found. apply lookup_inductive_declared_gen in found.
 destruct found as [found _]. unfold declared_minductive_gen in found.
 destruct ind as [name index]; cbn in *. unfold nested_map_inductive; cbn.
 f_equal. apply nested_swap_name_fixed; intro same; subst name;
 [rewrite left_missing in found|rewrite right_missing in found]; discriminate.
Qed.
Theorem nested_fresh_swap_reduction Γ t result :
 positivity_reduction Σ Γ t result ->
 ∑ next, positivity_reduction Σ Γ (nested_map_names (nested_swap_name left right) t) next *
   lift_erasure (nested_map_names (nested_swap_name left right) result) next.
Proof.
 apply nested_map_names_reduction.
 - exact nested_fresh_swap_constant_instance.
 - exact nested_fresh_swap_declared_head.
 - intros ind md body c cd u found selected.
   apply (nested_fresh_swap_branch_context wfΣ left right ind md body cd c u left_missing right_missing).
   split; [apply declared_inductive_from_gen; now apply lookup_inductive_declared_gen|exact selected].
Qed.
End FreshReduction.

(** * PCUICNestedPositivitySymbolicSignature *)

(** Signatures for interpreted nested fields retain declared/current arities
    and expose only active symbolic names. Adding a genuinely fresh marker
    preserves this invariant. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICNestedPositivity.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Local Open Scope type_scope.
Record nested_symbolic_signature (Σ:global_env_ext) kn (md:mutual_inductive_body)
 (heads:list nesting_head) (signature:nested_head_signature) := {
 nested_symbolic_models:nested_signature_models Σ signature;
 nested_symbolic_current:forall i body, nth_error md.(ind_bodies) i=Some body ->
   signature (mkInd kn i) None=Some(ind_realargs body);
 nested_symbolic_missing:forall name, lookup_env Σ name=None -> name<>kn ->
   All(fun h:nesting_head=>name<>h.1.(inductive_mind)) heads -> signature(mkInd name 0) None=None
}.
Arguments nested_symbolic_models {Σ kn md heads signature} _.
Arguments nested_symbolic_current {Σ kn md heads signature} _ _ _ _.
Arguments nested_symbolic_missing {Σ kn md heads signature} _ _ _ _ _.
Lemma nested_symbolic_extend Σ kn md heads signature name u arity
 (valid:nested_symbolic_signature Σ kn md heads signature)
 (missing:lookup_env Σ name=None) (foreign:name<>kn)
 (fresh:All(fun h:nesting_head=>name<>h.1.(inductive_mind)) heads) :
 nested_symbolic_signature Σ kn md ((mkInd name 0,u)::heads)
    (nested_signature_add signature (mkInd name 0) arity).
Proof.
 pose proof (nested_symbolic_missing valid name missing foreign fresh) as absent.
 constructor.
 - eapply nested_signature_models_extension; [exact(nested_symbolic_models valid)|].
   now apply nested_signature_add_extends.
 - intros i body chosen. eapply nested_signature_add_extends; [exact absent|].
   exact(nested_symbolic_current valid i body chosen).
 - intros candidate notfound other apart. destruct(nested_all_uncons apart) as [head tail]. cbn in head.
   unfold nested_signature_add. cbn. rewrite andb_true_r.
   destruct(eqb_spec (mkInd candidate 0) (mkInd name 0)) as [equal|different].
   + injection equal; contradiction.
   + exact(nested_symbolic_missing valid candidate notfound other tail).
Qed.

(** * PCUICNestedPositivitySaturationAbstraction *)

(** Abstraction preserves full application when a fresh symbolic head receives
    the original arity minus the removed uniform prefix. Actual parameter
    instantiation preserves this invariant without typing the symbolic head. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICNestedPositivity.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Local Open Scope type_scope.
Section Saturation.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (signature:nested_head_signature) (models:nested_signature_models Σ signature)
 (owner marker:inductive) (u:Instance.t) (nrec arity:nat)
 (original:signature owner None=Some arity) (fresh:signature marker None=None).
Let target := nested_signature_add signature marker (arity-nrec).
Lemma nested_abstraction_head_saturated parameters Γ source result :
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source result ->
 nested_head_saturated signature source -> nested_head_saturated target result.
Proof.
 revert parameters Γ source result. fix transport 5. intros parameters Γ source result abstraction saturated.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args args' different children
 |parameters Γ na sA sB A A' B B' domain body
 |parameters Γ na sA sB A A' B b b' domain body
 |parameters Γ t t' result reduces rest
 |parameters Γ s s' A A' rest |
 parameters Γ upT ups upf upf' rest].
 - eapply nested_head_saturated_extension; [apply nested_signature_add_extends; exact fresh|exact saturated].
 - cbn in saturated |- *. apply andb_and in saturated as [count arguments]. apply andb_and; split.
   + unfold nested_head_count,target. rewrite nested_signature_added. unfold nested_head_count in count. rewrite original in count.
     apply Nat.eqb_eq in count. now rewrite length_skipn,count,Nat.eqb_refl.
   + apply forallb_skipn. apply All_forallb. eapply All_impl; [now apply forallb_All|].
     intros t valid. eapply nested_head_saturated_extension; [apply nested_signature_add_extends;exact fresh|exact valid].
 - cbn in saturated |- *. apply andb_and in saturated as [head arguments]. apply andb_and; split.
   + rewrite <- (All2_length children). eapply nested_head_count_extension; [apply nested_signature_add_extends; exact fresh|exact head].
   + apply forallb_All in arguments. clear head. revert args args' children arguments. fix fields 3.
     intros args args' children arguments. destruct children as [|a b args args' child children]; cbn; [reflexivity|].
     destruct (nested_all_uncons arguments) as [valid remaining]. apply andb_and; split.
     * eapply transport; eassumption.
     * eapply fields; eassumption.
 - cbn in saturated |- *. apply andb_and in saturated as [domain_valid body_valid]. apply andb_and; split; eapply transport; eassumption.
 - cbn in saturated |- *. apply andb_and in saturated as [domain_valid body_valid]. apply andb_and; split; eapply transport; eassumption.
 - eapply transport; [exact rest|]. eapply nested_head_saturated_reduction; [exact wfΣ|exact models|exact reduces|exact saturated].
 - cbn in saturated |- *. eapply transport; eassumption.
 - cbn in saturated |- *. eapply transport; eassumption.
Qed.
Lemma nested_abstraction_instance_saturated parameters Γ source result inst actual :
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source result ->
 nested_head_saturated signature source -> forallb (nested_head_saturated signature) actual ->
 nested_head_saturated target (nested_constructor_instance inst actual result).
Proof.
 intros abstraction source_valid arguments. unfold nested_constructor_instance.
 apply nested_head_saturated_subst.
 - rewrite nested_head_saturated_instance. eapply nested_abstraction_head_saturated; eassumption.
 - rewrite forallb_rev. apply All_forallb. eapply All_impl; [now apply forallb_All|].
   intros t valid. eapply nested_head_saturated_extension; [apply nested_signature_add_extends;exact fresh|exact valid].
Qed.
End Saturation.

(** * PCUICNestedPositivityContextTransport *)

(** Nested positivity depends on a local context only through its length.
    In particular, changing a product domain retains the codomain witness after
    transporting it to the updated binder. Declaration-source abstraction
    witnesses stay in their original parameter contexts. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAstUtils PCUICAst PCUICTyping PCUICPositivityReduction PCUICInduction.
Import PCUICPositivitySpecification.
Import PCUICNestedPositivitySpec.

Module PCUICNestedPositivityContextTransport.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section ContextTransport.
Context {cf:checker_flags} (Σ:global_env_ext)(kn:kername)(md:mutual_inductive_body).
(** Positivity now also depends on which binders of the context are
    recursive (the capture premise of the nesting rule), so a transport
    between contexts must not turn a nonrecursive binder into a recursive
    one.  Recursive flags are closed under dependency, so this needs both
    that every name absent from a type (or body) of [Γ] is absent from the
    corresponding one of [Δ], and that the latter has no more free
    variables. *)
Definition nested_occurrence_term t t' :=
 (forall name, lookup_env Σ name = None -> no_ind_occ name t -> no_ind_occ name t') *
 (forall k n, noccur_plain k n t -> noccur_plain k n t').
Definition nested_occurrence_decl (d d':context_decl) :=
 nested_occurrence_term d.(decl_type) d'.(decl_type) *
 match d.(decl_body), d'.(decl_body) with
 | _, None => True
 | Some b, Some b' => nested_occurrence_term b b'
 | None, Some _ => False
 end.
Definition nested_occurrence_context (Γ Δ:context) :=
 All2 nested_occurrence_decl Γ Δ.
Lemma nested_occurrence_decl_refl d : nested_occurrence_decl d d.
Proof.
 split; [split; trivial|]. destruct (decl_body d); [split; trivial|exact I].
Qed.
Lemma nested_occurrence_context_refl Γ : nested_occurrence_context Γ Γ.
Proof. apply All2_refl. exact nested_occurrence_decl_refl. Qed.
Lemma nested_recursive_decl_context d d'
 (occ:forall name, lookup_env Σ name = None ->
   no_ind_occ name d.(decl_type) -> no_ind_occ name d'.(decl_type)) :
 nested_recursive_decl Σ d' -> nested_recursive_decl Σ d.
Proof.
 unfold nested_recursive_decl. intro rec. apply negb_true_iff. apply negb_true_iff in rec.
 apply not_true_is_false. intro all.
 pose proof (proj1 (all_ind_occ_spec _ _) all) as names.
 assert (all' : all_ind_occ (nested_declared Σ) d'.(decl_type)).
 { apply (proj2 (all_ind_occ_spec _ _)). intros name undeclared.
   apply occ; [|exact (names _ undeclared)].
   unfold nested_declared in undeclared. now destruct (lookup_env Σ name). }
 congruence.
Qed.
Lemma nested_capture_free_flags_impl flags flags' k t :
 Forall2 (fun b b' : bool => b' -> b) flags flags' ->
 nested_capture_free_flags flags k t -> nested_capture_free_flags flags' k t.
Proof.
 intro impl. induction impl as [|b b' flags flags' weaker _ ih] in k |- *; cbn; [trivial|].
 move=> /andb_and [here rest]. apply andb_and. split; [|now apply ih].
 destruct b'; [|reflexivity]. rw (weaker eq_refl) in here. exact here.
Qed.
Lemma nested_capture_free_flags_congr flags k t t'
 (same:forall k n, noccur_plain k n t = noccur_plain k n t') :
 nested_capture_free_flags flags k t = nested_capture_free_flags flags k t'.
Proof. induction flags as [|b flags ih] in k |- *; cbn; [reflexivity|]. now rw same ih. Qed.
Lemma nested_all_ind_occ_context t t'
 (occ:forall name, lookup_env Σ name = None -> no_ind_occ name t -> no_ind_occ name t') :
 all_ind_occ (nested_declared Σ) t -> all_ind_occ (nested_declared Σ) t'.
Proof.
 intro all. pose proof (proj1 (all_ind_occ_spec _ _) all) as names.
 apply (proj2 (all_ind_occ_spec _ _)). intros name undeclared.
 apply occ; [|exact (names _ undeclared)].
 unfold nested_declared in undeclared. now destruct (lookup_env Σ name).
Qed.
Lemma nested_capture_free_flags_noccur flags k t t'
 (occ:forall k n, noccur_plain k n t -> noccur_plain k n t') :
 nested_capture_free_flags flags k t -> nested_capture_free_flags flags k t'.
Proof.
 induction flags as [|b flags ih] in k |- *; cbn; [trivial|].
 move=> /andb_and [here rest]. apply andb_and. split; [|now apply ih].
 destruct b; [now apply occ|reflexivity].
Qed.
Lemma nested_rec_flag_context flags flags' d d'
 (weaker:Forall2 (fun b b' : bool => b' -> b) flags flags')
 (occ:nested_occurrence_decl d d') :
 nested_rec_flag Σ flags' d' -> nested_rec_flag Σ flags d.
Proof.
 destruct occ as [[tnames tvars] body].
 assert (capture : forall t t', nested_occurrence_term t t' ->
   negb (nested_capture_free_flags flags' 0 t') -> negb (nested_capture_free_flags flags 0 t)).
 { intros t t' [_ vars]. intro captured. apply negb_true_iff. apply negb_true_iff in captured.
   apply not_true_is_false. intro free.
   pose proof (nested_capture_free_flags_impl flags flags' 0 t' weaker
     (nested_capture_free_flags_noccur flags 0 t t' vars free)). congruence. }
 assert (alls : forall t t', nested_occurrence_term t t' ->
   negb (all_ind_occ (nested_declared Σ) t') -> negb (all_ind_occ (nested_declared Σ) t)).
 { intros t t' [names _]. intro rec. apply negb_true_iff. apply negb_true_iff in rec.
   apply not_true_is_false. intro all.
   pose proof (nested_all_ind_occ_context t t' names all). congruence. }
 unfold nested_rec_flag, nested_recursive_decl.
 move=> /orP [/orP [rec|captured]|bodyflag]; apply/orP.
 - left. apply/orP. left. exact (alls _ _ (tnames, tvars) rec).
 - left. apply/orP. right. exact (capture _ _ (tnames, tvars) captured).
 - right. destruct (decl_body d) as [b|], (decl_body d') as [b'|]; try discriminate; try contradiction.
   move: bodyflag => /orP [rec|captured]; apply/orP; [left; exact (alls _ _ body rec)|right; exact (capture _ _ body captured)].
Qed.
Lemma nested_rec_flags_context Γ Δ (occ:nested_occurrence_context Γ Δ) :
 Forall2 (fun b b' : bool => b' -> b) (nested_rec_flags Σ Γ) (nested_rec_flags Σ Δ).
Proof.
 induction occ as [|d d' Γ Δ here _ ih]; cbn; constructor; [|exact ih].
 exact (nested_rec_flag_context _ _ d d' ih here).
Qed.
Lemma nested_capture_free_context Γ Δ t (occ:nested_occurrence_context Γ Δ) :
 nested_capture_free Σ Γ t -> nested_capture_free Σ Δ t.
Proof.
 unfold nested_capture_free. apply nested_capture_free_flags_impl.
 exact (nested_rec_flags_context Γ Δ occ).
Qed.
Lemma nested_no_block_occ_context Γ Δ t (size:#|Γ|=#|Δ|) :
 no_block_occ kn Γ t -> no_block_occ kn Δ t.
Proof. rw(no_block_occ_context kn Γ Δ t size). trivial. Qed.
Lemma nested_absent_arguments_context Γ Δ args (size:#|Γ|=#|Δ|) :
 All(fun t => Box(no_block_occ kn Γ t))args -> All(fun t => Box(no_block_occ kn Δ t))args.
Proof. intro absent. eapply All_impl; [exact absent|]. intros t [free]. constructor.
 exact(nested_no_block_occ_context _ _ _ size free). Qed.
Fixpoint nested_positive_argument_context heads Γ t
 (positive:nested_positive_argument Σ kn md heads Γ t) {struct positive} :
 forall Δ, #|Γ|=#|Δ| -> nested_occurrence_context Γ Δ -> nested_positive_argument Σ kn md heads Δ t
with nested_positive_container_context heads Γ marker u t
 (positive:nested_positive_container Σ kn md heads Γ marker u t) {struct positive} :
 forall Δ, #|Γ|=#|Δ| -> nested_occurrence_context Γ Δ -> nested_positive_container Σ kn md heads Δ marker u t.
Proof.
 - destruct positive as [heads Γ t absent|heads Γ args ind body count absent current|
   heads Γ na sA sB A B absent positive|heads Γ na s b A B T positive|
   heads Γ t reduct reduced positive|heads Γ ind u args active absent|
   heads Γ ind u args container body nrec declared singleton independent zero foreign parameters bound count absent closed captures fields|
   heads Γ s s' A positive|heads Γ upT ups upf positive];
   intros Δ size occ.
   + apply npa_closed. exact(nested_no_block_occ_context _ _ _ size absent).
   + eapply npa_recursive; [exact count| |exact current]. eapply nested_absent_arguments_context; eassumption.
   + apply npa_product.
     * exact(nested_no_block_occ_context _ _ _ size absent).
     * eapply nested_positive_argument_context; [exact positive| |]; cbn; [now rw size|].
       constructor; [apply nested_occurrence_decl_refl|exact occ].
   + apply npa_let. eapply nested_positive_argument_context; eassumption.
   + eapply npa_reduction.
     * exact(positivity_reduction_context Σ Γ Δ _ _ reduced).
     * eapply nested_positive_argument_context; eassumption.
   + eapply npa_head; [exact active|]. eapply nested_absent_arguments_context; eassumption.
   + eapply npa_nested; try eassumption.
     * eapply nested_absent_arguments_context; eassumption.
     * now rw -size.
     * exact (nested_capture_free_context Γ Δ _ occ captures).
     * intros marker fresh different index headfree argsfree sourcefree.
       specialize(fields marker fresh different index headfree argsfree sourcefree).
       revert fields. generalize body.(ind_ctors). fix traverse 2.
       intros cds fields. destruct fields as [|cd cds [abstracted [abstraction positive]] tail].
       -- constructor.
       -- constructor; [|exact(traverse _ tail)]. exists abstracted. split; [exact abstraction|].
          eapply nested_positive_container_context; [exact positive| |].
          ++ rw !length_app size. reflexivity.
          ++ apply All2_app; [apply nested_occurrence_context_refl|exact occ].
   + apply npa_up. eapply nested_positive_argument_context; eassumption.
   + apply npa_upA. eapply nested_positive_argument_context; eassumption.
 - destruct positive as [heads Γ marker u args absent|
   heads Γ marker u na sA sB A B argument positive|
   heads Γ marker u na s b A B T positive|
   heads Γ marker u t reduct reduced positive]; intros Δ size occ.
   + apply npc_conclusion. eapply nested_absent_arguments_context; eassumption.
   + apply npc_product.
     * eapply nested_positive_argument_context; eassumption.
     * eapply nested_positive_container_context; [exact positive| |]; cbn; [now rw size|].
       constructor; [apply nested_occurrence_decl_refl|exact occ].
   + apply npc_let. eapply nested_positive_container_context; eassumption.
   + eapply npc_reduction.
     * exact(positivity_reduction_context Σ Γ Δ _ _ reduced).
     * eapply nested_positive_container_context; eassumption.
Defined.
Theorem nested_positive_constructor_context i Γ t
 (positive:nested_positive_constructor Σ kn md i Γ t) :
 forall Δ, #|Γ|=#|Δ| -> nested_occurrence_context Γ Δ -> nested_positive_constructor Σ kn md i Δ t.
Proof.
 induction positive; intros Δ size occ.
 - apply npc_outer_conclusion. eapply nested_absent_arguments_context; eassumption.
 - apply npc_outer_product.
   + eapply nested_positive_argument_context; eassumption.
   + apply IHpositive; cbn; [now rw size|]. constructor; [apply nested_occurrence_decl_refl|exact occ].
 - apply npc_outer_let. now apply IHpositive.
Qed.
End ContextTransport.

(** Abstraction's local context only indexes selected reductions. Unlike
    positivity, its transport therefore needs no context-length agreement. *)
Section AbstractionContext.
Context {cf:checker_flags}(Σ:global_env_ext)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Theorem nested_abstraction_context : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall Δ, abstract_nested_constructor Σ owner marker u nrec parameters Δ source output.
Proof.
 fix transport 5. intros parameters Γ source output abstraction Δ.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sA sB A B A' B' domain body
 |parameters Γ na sA sB A B b A' b' domain body
 |parameters Γ source middle output reduction rest
 |parameters Γ s s' A A' body |
 parameters Γ upT ups upf upf' body].
 - now apply anc_closed.
 - apply anc_recursive; [|exact absent]. eapply All2_impl; [exact uniform|].
   intros a b [r [steps up]]. exists r. split; [|exact up].
   exact (up_reduct_map _ _ _ _ (fun t => t) ltac:(intros; do 2 eexists; reflexivity)
     ltac:(intros; do 2 eexists; reflexivity)
     (fun x y step => up_reduct_red _ _ _ _ (positivity_reduction_context Σ Γ Δ _ _ step)) _ _ steps).
 - apply anc_inductive; [exact foreign|].
   revert args outputs fields. fix traverse 3. intros args outputs fields.
   destruct fields as [|a b args outputs first rest].
   + constructor.
   + constructor; [exact(transport _ _ _ _ first Δ)|exact(traverse _ _ rest)].
 - apply anc_product; [exact(transport _ _ _ _ domain Δ)|exact(transport _ _ _ _ body _)].
 - apply anc_lambda; [exact(transport _ _ _ _ domain Δ)|exact(transport _ _ _ _ body _)].
 - eapply anc_reduction; [exact(positivity_reduction_context Σ Γ Δ _ _ reduction)|].
   exact(transport _ _ _ _ rest Δ).
 - apply anc_up. exact(transport _ _ _ _ body Δ).
 - apply anc_upA. exact(transport _ _ _ _ body Δ).
Qed.
End AbstractionContext.
End PCUICNestedPositivityContextTransport.
Export PCUICNestedPositivityContextTransport.

(** * PCUICNestedPositivityPreservation *)

Set Default Goal Selector "1".
(** Forward preservation of nested positivity under selected reduction.
    Symbolic fields need no typing derivation; freshness of the current block
    and well-formed declarations suffice. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction PCUICNestedPositivity.
Import PCUICNestedPositivitySpec.

Module PCUICNestedPositivityPreservation.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Section Checked.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (kn:kername) (md:mutual_inductive_body)
 (missing:lookup_env Σ kn=None).
(** A positive sort lift has a positive body. *)
Lemma nested_positive_argument_up_inv heads Γ t
 (positive:nested_positive_argument Σ kn md heads Γ t) :
 forall s1 s2 g, t = tUp s1 s2 g -> nested_positive_argument Σ kn md heads Γ g.
Proof.
 revert heads Γ t positive. fix ih 4. intros heads Γ t positive s1 s2 g e.
 destruct positive as [heads Γ t absent|heads Γ args ind body count absent declared|
 heads Γ na sA sB A B absent positive|heads Γ na s b A B T positive|
 heads Γ t reduct reduced positive|heads Γ ind u args active absent|
 heads Γ ind u args container body nrec declared singleton zero foreign parameters bound count indices absent closed fields|
 heads Γ s s' A positive|heads Γ upT ups upf positive]; try discriminate e.
 - subst t. apply npa_closed. exact absent.
 - change (positivity_reduction Σ Γ t reduct) in reduced.
   destruct reduced as [t|t middle reduct first rest].
   + exact(ih _ _ _ positive _ _ _ e).
   + exfalso. subst t. exact(@step_shape Σ Γ _ _ first).
 - injection e; intros; subst. exact positive.
Qed.
Theorem nested_positive_argument_step heads Γ t
 (positive:nested_positive_argument Σ kn md heads Γ t) :
 forall result, positivity_step Σ Γ t result ->
 nested_positive_argument Σ kn md heads Γ result.
Proof.
 revert heads Γ t positive. fix ih 4. intros heads Γ t positive result step.
 destruct positive as [heads Γ t absent|heads Γ args ind body count absent declared|
 heads Γ na sA sB A B absent positive|heads Γ na s b A B T positive|
 heads Γ t reduct reduced positive|heads Γ ind u args active absent|
 heads Γ ind u args container body nrec declared singleton zero foreign parameters bound count indices absent closed fields|
 heads Γ s s' A positive|heads Γ upT ups upf positive].
 - apply npa_closed. eapply nested_no_block_occ_step; eassumption.
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - assert (result=subst [b] 0 B) by (eapply let_step_inv; exact step). now subst result.
 - change (positivity_reduction Σ Γ t reduct) in reduced.
   destruct reduced as [t|t middle reduct first rest].
   + exact(ih _ _ _ positive _ step).
   + assert(same:middle=result) by (eapply positivity_step_deterministic; eassumption).
     subst result. eapply npa_reduction; eassumption.
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - destruct(positivity_step_upA_inv _ _ _ _ _ _ step) as [[g [-> inner_step]]|[s1 [s2 [g [eg ->]]]]].
   + apply npa_upA. exact(ih _ _ _ positive _ inner_step).
   + apply npa_upA. exact(nested_positive_argument_up_inv _ _ _ positive _ _ _ eg).
Qed.
Theorem nested_positive_container_step heads Γ marker u t
 (positive:nested_positive_container Σ kn md heads Γ marker u t) :
 forall result, positivity_step Σ Γ t result ->
 nested_positive_container Σ kn md heads Γ marker u result.
Proof.
 revert heads Γ marker u t positive. fix ih 6.
 intros heads Γ marker u t positive result step.
 destruct positive as [heads Γ marker u args absent|
 heads Γ marker u na sA sB A B argument positive|
 heads Γ marker u na s b A B T positive|
 heads Γ marker u t reduct reduced positive].
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - assert (result=subst [b] 0 B) by (eapply let_step_inv; exact step). now subst result.
 - change (positivity_reduction Σ Γ t reduct) in reduced.
   destruct reduced as [t|t middle reduct first rest].
   + exact(ih _ _ _ _ _ positive _ step).
   + assert(same:middle=result) by (eapply positivity_step_deterministic; eassumption).
     subst result. eapply npc_reduction; eassumption.
Qed.
Theorem nested_positive_constructor_step i Γ t result :
 nested_positive_constructor Σ kn md i Γ t ->
 positivity_step Σ Γ t result -> nested_positive_constructor Σ kn md i Γ result.
Proof.
 intros positive step. destruct positive.
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - assert (result=subst [b] 0 B) by (eapply let_step_inv; exact step). now subst result.
Qed.
Theorem nested_positive_argument_reduction heads Γ t result :
 positivity_reduction Σ Γ t result -> nested_positive_argument Σ kn md heads Γ t ->
 nested_positive_argument Σ kn md heads Γ result.
Proof. induction 1; intros positive; [exact positive|]. apply IHX. eapply nested_positive_argument_step; eassumption. Qed.
Theorem nested_positive_container_reduction heads Γ marker u t result :
 positivity_reduction Σ Γ t result -> nested_positive_container Σ kn md heads Γ marker u t ->
 nested_positive_container Σ kn md heads Γ marker u result.
Proof. induction 1; intros positive; [exact positive|]. apply IHX. eapply nested_positive_container_step; eassumption. Qed.
Theorem nested_positive_constructor_reduction i Γ t result :
 positivity_reduction Σ Γ t result -> nested_positive_constructor Σ kn md i Γ t ->
 nested_positive_constructor Σ kn md i Γ result.
Proof. induction 1; intros positive; [exact positive|]. apply IHX. eapply nested_positive_constructor_step; eassumption. Qed.
End Checked.
End PCUICNestedPositivityPreservation.
Export PCUICNestedPositivityPreservation.

(** * PCUICNestedPositivityUniverseReduction *)

(** Universe instantiation preserves selected positivity steps, reduction chains,
    and constructor-abstraction witnesses. These are structural results: neither
    source nor abstracted output needs a typing judgment. Term substitution is handled in
    PCUICNestedPositivitySubstitutionReduction; normalization under binders
    remains separate. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICCases PCUICClosed PCUICUnivSubst PCUICPositivityReduction.
Import PCUICUnivSubstitutionConv.
Import PCUICNestedPositivitySpec.

Module PCUICNestedPositivityUniverseReduction.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_instance_unfold_fix u defs idx narg body :
 unfold_fix defs idx=Some(narg,body) ->
 unfold_fix (subst_instance u defs) idx=Some(narg,subst_instance u body).
Proof.
 unfold unfold_fix. change (nth_error (subst_instance u defs) idx) with
 (nth_error(map(subst_instance u) defs)idx). rw nth_error_map.
 destruct(nth_error defs idx) as [d|]; [|discriminate].
 intro same. injection same as <- <-. cbn.
 now rw subst_instance_subst fix_subst_instance_subst.
Qed.
Lemma nested_instance_unfold_cofix u defs idx narg body :
 unfold_cofix defs idx=Some(narg,body) ->
 unfold_cofix (subst_instance u defs) idx=Some(narg,subst_instance u body).
Proof.
 unfold unfold_cofix. change (nth_error (subst_instance u defs) idx) with
 (nth_error(map(subst_instance u) defs)idx). rw nth_error_map.
 destruct(nth_error defs idx) as [d|]; [|discriminate].
 intro same. injection same as <- <-. cbn.
 now rw subst_instance_subst cofix_subst_instance_subst.
Qed.
Lemma nested_instance_telescope_binder u t k :
 telescope_binder k (subst_instance u t)=telescope_binder k t.
Proof. induction t in k |- *; cbn; try reflexivity.
 all: first [ apply IHt | destruct k; cbn; [reflexivity|apply IHt2] | apply IHt3 | apply IHt2 ].
Qed.
Lemma nested_instance_fix_relevance u defs idx :
 fix_recursive_relevance (subst_instance u defs) idx=fix_recursive_relevance defs idx.
Proof.
 unfold fix_recursive_relevance. change(nth_error(subst_instance u defs)idx) with
 (nth_error(map(subst_instance u)defs)idx). rw nth_error_map.
 destruct(nth_error defs idx) as [d|]; cbn; [|reflexivity].
 now rw nested_instance_telescope_binder.
Qed.
Lemma nested_instance_constructor_argument u n args :
 is_constructor n(map(subst_instance u) args)=is_constructor n args.
Proof.
 unfold is_constructor. rw nth_error_map. destruct(nth_error args n) as [t|]; cbn; [|reflexivity].
 apply isConstruct_app_subst_instance.
Qed.
Lemma nested_instance_isApp u t : isApp(subst_instance u t)=isApp t.
Proof. destruct t; reflexivity. Qed.
Lemma nested_instance_decompose u t :
 decompose_app(subst_instance u t)=
 (subst_instance u (fst(decompose_app t)),map(subst_instance u)(snd(decompose_app t))).
Proof.
 destruct(decompose_app t) as [head args] eqn:shape; cbn.
 pose proof(decompose_app_notApp _ _ _ shape) as nonapp.
 apply decompose_app_inv in shape. subst t. rw subst_instance_mkApps.
 apply decompose_app_mkApps. now rw nested_instance_isApp nonapp.
Qed.
Lemma nested_instance_fix_spine u t : fix_spine(subst_instance u t)=fix_spine t.
Proof. unfold fix_spine. rw nested_instance_decompose. cbn.
 destruct(fst(decompose_app t)); reflexivity. Qed.
Lemma nested_instance_iota ind md cd npar p args br u :
 subst_instance u(positivity_iota_red ind md cd npar p args br)=
 positivity_iota_red ind md cd npar (subst_instance u p)
   (map(subst_instance u)args) (map_branch(subst_instance u) id br).
Proof.
 unfold positivity_iota_red. rw subst_instance_subst -map_skipn -map_rev.
 f_equal. rw expand_lets_subst_instance. f_equal.
 unfold pre_case_branch_context_gen. apply inst_case_context_subst_instance.
Qed.
Lemma nested_instance_annot_update u (a:app_annot) t :
 subst_instance u (mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) t)=
 mk_app_annot (subst_instance u a).(aa_name) (subst_instance u a).(aa_sdom)
   (subst_instance u a).(aa_scod) (subst_instance u a).(aa_dom)
   (subst_instance u a).(aa_cod) (subst_instance u t).
Proof. destruct a. reflexivity. Qed.
Section InstanceValues.
Context (u : Instance.t).
Lemma nested_instance_upA_shape T s' x :
 ∑ T' r', subst_instance u (tUpA T s' x) = tUpA T' r' (subst_instance u x).
Proof. do 2 eexists. reflexivity. Qed.
Lemma nested_instance_lambda_shape na sA sB A B b :
 ∑ na' sA' sB' A' B' b', subst_instance u (tLambda na sA sB A B b) = tLambda na' sA' sB' A' B' b'.
Proof. do 6 eexists. reflexivity. Qed.
Lemma nested_instance_fix_shape mfix idx args d : nth_error mfix idx = Some d ->
 ∑ mfix' args' d', (subst_instance u (mkApps (tFix mfix idx) args) = mkApps (tFix mfix' idx) args') *
   ((nth_error mfix' idx = Some d') * ((d'.(rarg) = d.(rarg)) * (#|args'| = #|args|))).
Proof.
 intro nth. rw subst_instance_mkApps.
 exists (map (map_def_su (subst_instance_sort u) (subst_instance u) (subst_instance u)) mfix), (map (subst_instance u) args),
   (map_def_su (subst_instance_sort u) (subst_instance u) (subst_instance u) d).
 split; [reflexivity|]. split; [rw nth_error_map nth; reflexivity|].
 split; [reflexivity|now rw length_map].
Qed.
Lemma nested_instance_cofix_shape mfix idx args :
 ∑ mfix' args', subst_instance u (mkApps (tCoFix mfix idx) args) = mkApps (tCoFix mfix' idx) args'.
Proof. rw subst_instance_mkApps. do 2 eexists. reflexivity. Qed.
Lemma nested_instance_construct_shape ind k v args :
 ∑ ind' u' args', subst_instance u (tConstruct ind k v args) = tConstruct ind' k u' args'.
Proof. do 3 eexists. reflexivity. Qed.
Lemma nested_instance_pos_lift_value t :
 pos_lift_value t = true -> pos_lift_value (subst_instance u t) = true.
Proof.
 exact (value_map_lift _ nested_instance_upA_shape nested_instance_lambda_shape
   nested_instance_fix_shape nested_instance_cofix_shape nested_instance_construct_shape t).
Qed.
Lemma nested_instance_pos_cofix_value t :
 pos_cofix_value t = true -> pos_cofix_value (subst_instance u t) = true.
Proof.
 exact (value_map_cofix _ nested_instance_upA_shape nested_instance_lambda_shape
   nested_instance_fix_shape nested_instance_cofix_shape nested_instance_construct_shape t).
Qed.
Lemma nested_instance_pos_elim_value t :
 pos_elim_value t = true -> pos_elim_value (subst_instance u t) = true.
Proof.
 exact (value_map_elim _ nested_instance_upA_shape nested_instance_lambda_shape
   nested_instance_fix_shape nested_instance_cofix_shape nested_instance_construct_shape t).
Qed.
Lemma nested_instance_pos_drop_value t :
 pos_lift_value t || pos_cofix_value t = true ->
 pos_lift_value (subst_instance u t) || pos_cofix_value (subst_instance u t) = true.
Proof.
 exact (value_map_drop _ nested_instance_upA_shape nested_instance_lambda_shape
   nested_instance_fix_shape nested_instance_cofix_shape nested_instance_construct_shape t).
Qed.
Lemma nested_instance_arity_core T : arity_core (subst_instance u T) = subst_instance u (arity_core T).
Proof.
 induction T; try reflexivity;
 first [ exact IHT | exact (f_equal (tProd _ _ _ _) IHT2) ].
Qed.
Lemma arity_shape_instance T : arity_shape (subst_instance u T) T.
Proof.
 unfold arity_shape. induction T; try reflexivity;
 first [ exact IHT | exact (f_equal sg_prod IHT2) ].
Qed.
Lemma nested_instance_arity_pushable T : arity_pushable (subst_instance u T) = arity_pushable T.
Proof. exact (arity_shape_pushable _ _ (arity_shape_instance T)). Qed.
End InstanceValues.
Section Reduction.
Context (Σ:global_env_ext) (instance:Instance.t).
Theorem nested_positivity_step_instance Γ t result :
 positivity_step Σ Γ t result ->
 positivity_step Σ Γ (subst_instance instance t) (subst_instance instance result).
Proof.
 induction 1 as [na sA sB A B na' sA' sB' A' B' b a
 |na sB b B t T
 |c decl body u lookup has_body bodyclosed
 |ci k u args p brs br md body cd lookup relevant ctor branch count params closed binders
 |p u pars s defs idx args narg fn unfolds
 |p u pars s args u' arg found
 |defs idx args narg fn fixrel unfolds constructor
 |defs idx pre a suffix a' narg fn fixrel unfolds count step ih
 |na sA sB A B s s' f a
 |ci p s s' c brs md idecl lookup relevant
 |p u pars s0 s s' c
 |defs idx pre a suffix s s' x narg fn fixrel unfolds count harg
 |na sA sB A B head head' a notfix step ih
 |ci p c c' brs md body lookup relevant step ih
 |p u pars s c c' step ih
 |T s' g0 g' step ih
 |na sA sB A B T na' sA' sB' A' B' s s' g0 a core concl value
 |na sA sB A B T s' g0 a unpush value
 |ci p T s' c brs md idecl lookup relevant value
 |p u pars s0 T s' c value
 |defs idx pre a suffix T s' x narg fn fixrel unfolds count harg value
 |T s' s1 s2 g
 |na sA sB A B T na' sA' sB' A' B' s s' g0 a core concl value].
 - cbn. rw subst_instance_subst. apply pos_beta.
 - cbn. rw subst_instance_subst. apply pos_zeta.
 - change(positivity_step Σ Γ (tConst c(subst_instance instance u)) (subst_instance instance(body@[u]))).
   rw subst_instance_two. eapply pos_delta; eassumption.
 - rw nested_instance_iota. cbn -[positivity_iota_red].
   eapply pos_iota; try eassumption.
   + rw nth_error_map branch. reflexivity.
   + now rw length_map.
   + now rw length_map.
 - cbn -[mkApps]. rw !subst_instance_mkApps. cbn -[mkApps].
   eapply pos_cofix_proj. now apply nested_instance_unfold_cofix.
 - cbn. apply pos_proj. now rw nth_error_map found.
 - rw !subst_instance_mkApps. cbn -[mkApps]. eapply pos_fix.
   + rw nested_instance_fix_relevance. exact fixrel.
   + now apply nested_instance_unfold_fix.
   + change(is_constructor narg (map aa_arg(map(subst_instance instance)args))=true).
     rw map_map -(map_map aa_arg (subst_instance instance) args).
     now rw nested_instance_constructor_argument.
 - rw !subst_instance_mkApps. cbn -[mkApps]. rw !map_app. cbn -[mkApps].
   rw (nested_instance_annot_update instance a a'). eapply pos_fix_arg with (pre:=map(subst_instance instance)pre) (a:=subst_instance instance a) (suffix:=map(subst_instance instance)suffix).
   + rw nested_instance_fix_relevance. exact fixrel.
   + now apply nested_instance_unfold_fix.
   + now rw length_map.
   + exact ih.
 - cbn. apply pos_up_app.
 - cbn. eapply pos_up_case; eassumption.
 - cbn. apply pos_up_proj.
 - rw !subst_instance_mkApps. cbn -[mkApps]. rw !map_app. cbn -[mkApps].
   rw (nested_instance_annot_update instance a x). eapply pos_up_fix_arg with (pre:=map(subst_instance instance)pre) (a:=subst_instance instance a) (suffix:=map(subst_instance instance)suffix).
   + rw nested_instance_fix_relevance. exact fixrel.
   + now apply nested_instance_unfold_fix.
   + now rw length_map.
   + destruct a; cbn in harg |- *. now rw harg.
 - cbn. apply pos_step_app; [now rw nested_instance_fix_spine|exact ih].
 - cbn. eapply pos_step_case; eassumption.
 - cbn. apply pos_step_proj. exact ih.
 - cbn. apply pos_step_upA. exact ih.
 - rw (PCUICUnivSubstitutionConv.subst_instance_up_at instance). unfold subst1. rw subst_instance_subst.
   eapply pos_upA_beta.
   + exact (eq_trans (nested_instance_arity_core instance T) (f_equal (subst_instance instance) core)).
   + exact (PCUICUnivSubstitutionConv.subst_instance_arity_concl instance _ _ concl).
   + exact (nested_instance_pos_lift_value instance _ value).
 - cbn. apply pos_upA_app.
   + exact (eq_trans (nested_instance_arity_pushable instance T) unpush).
   + exact (nested_instance_pos_drop_value instance _ value).
 - cbn. eapply pos_upA_case; [eassumption|eassumption|].
   exact (nested_instance_pos_elim_value instance _ value).
 - cbn. apply pos_upA_proj. exact (nested_instance_pos_elim_value instance _ value).
 - rw !subst_instance_mkApps. cbn -[mkApps]. rw !map_app. cbn -[mkApps].
   rw (nested_instance_annot_update instance a x). eapply pos_upA_fix_arg with (pre:=map(subst_instance instance)pre) (a:=subst_instance instance a) (suffix:=map(subst_instance instance)suffix).
   + rw nested_instance_fix_relevance. exact fixrel.
   + now apply nested_instance_unfold_fix.
   + now rw length_map.
   + destruct a; cbn in harg |- *. now rw harg.
   + exact (nested_instance_pos_elim_value instance _ value).
 - cbn. apply pos_upA_up.
 - rw (PCUICUnivSubstitutionConv.subst_instance_up_at instance). unfold subst1. rw subst_instance_subst.
   eapply pos_upA_cofix.
   + exact (eq_trans (nested_instance_arity_core instance T) (f_equal (subst_instance instance) core)).
   + exact (PCUICUnivSubstitutionConv.subst_instance_arity_concl instance _ _ concl).
   + exact (nested_instance_pos_cofix_value instance _ value).
Qed.
Theorem nested_positivity_reduction_instance Γ t result :
 positivity_reduction Σ Γ t result ->
 positivity_reduction Σ Γ (subst_instance instance t) (subst_instance instance result).
Proof. induction 1; [apply pos_red_refl|]. eapply pos_red_step;
 [now apply nested_positivity_step_instance|exact IHX]. Qed.
End Reduction.

Lemma nested_instance_lifted_parameters u parameters :
 map(subst_instance u)(map(lift 1 0)parameters)=map(lift 1 0)(map(subst_instance u)parameters).
Proof. rw !map_map. apply map_ext. intro t. apply subst_instance_lift. Qed.
Section Abstraction.
Context {cf:checker_flags} (Σ:global_env_ext) (instance:Instance.t) (owner marker:inductive) (u:Instance.t) (nrec:nat).
Theorem nested_abstraction_instance : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall Δ, abstract_nested_constructor Σ owner marker (subst_instance instance u) nrec
 (map(subst_instance instance)parameters) Δ (subst_instance instance source) (subst_instance instance output).
Proof.
 fix transform 5. intros parameters Γ source output abstraction Δ.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sA sB A B A' B' domain body
 |parameters Γ na sA sB A B b A' b' domain body
 |parameters Γ source middle output reduction rest
 |parameters Γ s s' A A' body |
 parameters Γ upT ups upf upf' body].
 - apply anc_closed. now rw no_ind_occ_subst_instance.
 - cbn. rw -skipn_map. apply anc_recursive.
   + rw firstn_map. apply All2_map. eapply All2_impl; [exact uniform|].
     intros a b [r [reduced up]]. exists r@[instance]. split.
     * eapply (up_reduct_map _ _ _ _ (fun t => t@[instance])); [intros; do 2 eexists; reflexivity|intros; do 2 eexists; reflexivity| |exact reduced].
       intros x y step. apply up_reduct_red. eapply positivity_reduction_context.
       exact(nested_positivity_reduction_instance Σ instance Γ x y step).
     * exact (up_of_map (fun t => t@[instance]) ltac:(intros; do 2 eexists; reflexivity)
         ltac:(intros; do 2 eexists; reflexivity) _ _ up).
   + apply All_map. eapply All_impl; [exact absent|]. intros a free.
     now rw no_ind_occ_subst_instance.
 - cbn. apply anc_inductive; [exact foreign|]. apply All2_map.
   revert args outputs fields. fix traverse 3. intros args outputs fields.
   destruct fields as [|a b args outputs first rest].
   + constructor.
   + constructor; [exact(transform parameters Γ a b first Δ)|exact(traverse args outputs rest)].
 - cbn. apply anc_product.
   + exact(transform _ _ _ _ domain Δ).
   + rw -nested_instance_lifted_parameters. exact(transform _ _ _ _ body _).
 - cbn. apply anc_lambda.
   + exact(transform _ _ _ _ domain Δ).
   + rw -nested_instance_lifted_parameters. exact(transform _ _ _ _ body _).
 - eapply anc_reduction.
   + eapply positivity_reduction_context.
     exact(nested_positivity_reduction_instance Σ instance Γ source middle reduction).
   + exact(transform _ _ _ _ rest Δ).
 - cbn. apply anc_up. exact(transform _ _ _ _ body Δ).
 - cbn. apply anc_upA. exact(transform _ _ _ _ body Δ).
Qed.
End Abstraction.
End PCUICNestedPositivityUniverseReduction.
Export PCUICNestedPositivityUniverseReduction.

(** * PCUICNestedPositivityReductionMetadataDef *)

(** The computational metadata of a term, stated before the substitution of
    reduction steps, whose theorem reads it: at an arity lift the metadata
    records that the stored arity is pushable (TO_REVIEW note 104). The
    theorems that establish and preserve the metadata come later, in
    [PCUICNestedPositivityReductionMetadata]. *)
Module PCUICNestedPositivityReductionMetadataDef.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICLiftSubst PCUICCases PCUICPositivityReduction.
Import PCUICNestedPositivitySpec.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
#[local] Arguments arity_pushable : simpl never.
Definition nested_case_head_metadata (Σ:global_env) ci (p:predicate term) : bool :=
 match lookup_inductive Σ ci.(ci_ind) with
 | Some(md,body) => match body.(ind_kelim) with None=>false | Some _=>
   Nat.eqb ci.(ci_npar) md.(ind_npars) &&
   eqb(subst_instance p.(puinst)(abstract_ind_instance md)) p.(puinst) &&
   Nat.eqb #|p.(pparams)| md.(ind_npars) end
 | None=>false end.
Fixpoint nested_reduction_metadata (Σ:global_env) (t:term) : bool :=
 match t with
 | tRel _ | tVar _ | tSort _ | tConst _ _ | tNat _ _ => true
 | tUp _ _ A => nested_reduction_metadata Σ A
 | tEvar _ args => forallb (nested_reduction_metadata Σ) args
 | tProd _ _ _ A B => nested_reduction_metadata Σ A && nested_reduction_metadata Σ B
 | tLambda _ _ _ A _ body => nested_reduction_metadata Σ A && nested_reduction_metadata Σ body
 | tLetIn _ _ value A body _ => nested_reduction_metadata Σ value && nested_reduction_metadata Σ A && nested_reduction_metadata Σ body
 | tApp _ _ _ _ _ f a => nested_reduction_metadata Σ f && nested_reduction_metadata Σ a
 | tInd ind _ args => forallb (nested_reduction_metadata Σ) args
 | tConstruct ind c _ args => nested_head_count(nested_declared_signature Σ) ind (Some c) #|args| && forallb (nested_reduction_metadata Σ) args
 | tCase ci p c branches => nested_case_head_metadata Σ ci p && ( forallb (nested_reduction_metadata Σ) p.(pparams) && nested_reduction_metadata Σ p.(preturn) && nested_reduction_metadata Σ c && forallb (fun b=>nested_reduction_metadata Σ b.(bbody)) branches)
 | tProj _ _ _ _ c => nested_reduction_metadata Σ c
 | tFix defs _ | tCoFix defs _ => forallb (test_def (nested_reduction_metadata Σ) (nested_reduction_metadata Σ)) defs
 | tPrim p => test_prim (nested_reduction_metadata Σ) p
 | tUpA T _ f => arity_pushable T && nested_reduction_metadata Σ f
 end.
Lemma nested_reduction_metadata_spine Σ head args :
 nested_reduction_metadata Σ(mkApps head args)=nested_reduction_metadata Σ head &&
 forallb(fun a=>nested_reduction_metadata Σ a.(aa_arg)) args.
Proof.
 induction args in head |- *; cbn; [now rw andb_true_r|]. rw IHargs. cbn. now rw andb_assoc.
Qed.

Lemma arity_product_pushable na sA sB A B s :
 arity_concl B = Some s -> arity_pushable (tProd na sA sB A B) = true.
Proof.
 intro h. unfold arity_pushable. cbn [arity_core].
 rewrite (arity_core_arity _ _ h) h. reflexivity.
Qed.
Lemma arity_sig_lift_arity n k T : sig_arity (arity_sig (lift n k T)) = sig_arity (arity_sig T).
Proof.
 induction T in k |- *; cbn [lift arity_sig sig_arity];
 first [reflexivity | now apply IHT | now apply IHT2].
Qed.
Lemma arity_pushable_lift n k T : arity_pushable (lift n k T) = arity_pushable T.
Proof.
 rewrite !arity_pushable_sig.
 induction T in k |- *; cbn [lift arity_sig sig_pushable];
 first [reflexivity | now apply IHT | apply arity_sig_lift_arity].
Qed.
Lemma arity_sig_subst_arity l k T :
 sig_arity (arity_sig T) = true -> arity_sig (subst l k T) = arity_sig T.
Proof.
 induction T in k |- *; cbn [subst arity_sig sig_arity]; intro h;
 first [discriminate h | reflexivity | now apply IHT | (f_equal; now apply IHT2)].
Qed.
Lemma arity_pushable_subst l k T : arity_pushable T -> arity_pushable (subst l k T).
Proof.
 unfold is_true. rewrite !arity_pushable_sig.
 induction T in k |- *; cbn [subst arity_sig sig_pushable]; intro h;
 first [discriminate h | now apply IHT
       | (rewrite (arity_sig_subst_arity l (S k) _ h); exact h)].
Qed.
Lemma arity_core_subst l k T s :
 arity_concl (arity_core T) = Some s -> arity_core (subst l k T) = subst l k (arity_core T).
Proof.
 induction T in k |- *; cbn [subst arity_core arity_concl]; intro h;
 first [discriminate h | reflexivity | now apply IHT | (f_equal; now apply IHT2)].
Qed.
Lemma nested_reduction_metadata_up_at Σ X s s' g :
 arity_concl X = Some s ->
 nested_reduction_metadata Σ (up_at X s' g) = nested_reduction_metadata Σ g.
Proof.
 destruct X; cbn [arity_concl]; intro h; try discriminate h; [reflexivity|].
 cbn [up_at nested_reduction_metadata]. now rewrite (arity_product_pushable _ _ _ _ _ _ h).
Qed.
Lemma nested_reduction_metadata_upA Σ na sA sB A B s s' f :
 arity_concl B = Some s -> nested_reduction_metadata Σ f ->
 nested_reduction_metadata Σ (tUpA (tProd na sA sB A B) s' f).
Proof.
 intros h valid. cbn [nested_reduction_metadata].
 now rewrite (arity_product_pushable _ _ _ _ _ _ h).
Qed.
End PCUICNestedPositivityReductionMetadataDef.
Export PCUICNestedPositivityReductionMetadataDef.

(** * PCUICNestedPositivitySubstitutionReduction *)

(** Substitution preserves every selected positivity step and reduction chain,
    including declaration-derived case contexts with local definitions and
    recursive-definition unfolding. The structural commutation results need no
    typing of either endpoint. Combined with universe instantiation, they carry
    abstracted-output reductions through actual-parameter substitution and
    preserve nested positivity of the resulting fields. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICCases PCUICClosed PCUICLiftSubst PCUICSigmaCalculus PCUICContextSubst PCUICPositivityReduction PCUICTyping PCUICGuardSpecification.
Import PCUICUnivSubstitutionConv.
Import PCUICNestedPositivitySpec.
Import Lia.

Module PCUICNestedPositivitySubstitutionReduction.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma nested_context_subst_substitution values k Γ args σ :
 context_subst Γ args σ ->
 context_subst (subst_context values k Γ) (map(subst values k)args) (map(subst values k)σ).
Proof.
 intro supplied. induction supplied; rw ?subst_context_snoc; cbn; try constructor; try assumption.
 - rw map_app. cbn. constructor. assumption.
 - rw distr_subst. rw -(context_subst_length supplied).
   replace(#|Γ|+k) with (k+#|Γ|)%nat by lia. constructor. assumption.
Qed.
Lemma nested_substitution_iota_context values k Γ args body :
 context_assumptions Γ=#|args| ->
 subst values k(subst0(List.rev args)(expand_lets Γ body)) =
 subst0(List.rev(map(subst values k)args))
  (expand_lets(subst_context values k Γ)(subst values(#|Γ|+k)body)).
Proof.
 intro count. pose proof(mk_ctx_subst_spec count) as supplied.
 pose proof(nested_context_subst_substitution values k _ _ _ supplied) as mapped.
 rw -(context_subst_subst_expand_lets _ _ _ _ 0 supplied).
 rw -(context_subst_subst_expand_lets _ _ _ _ 0 mapped).
 rw distr_subst (context_subst_length supplied). reflexivity.
Qed.
Lemma nested_substitution_context_compose values k parameters Γ :
 subst_context values k(subst_context parameters 0 Γ)=
 subst_context(map(subst values k)parameters)0
  (subst_context values(#|parameters|+k)Γ).
Proof.
 induction Γ as [|[na [b|] T s] Γ ih]; rw ?subst_context_snoc; cbn; try reflexivity;
 rw ?subst_context_length; unfold subst_decl,map_decl; cbn;
 rw ?Nat.add_0_r; f_equal; try exact ih;
 now rw !distr_subst_rec !Nat.add_assoc.
Qed.
Lemma nested_substitution_context_closed values k Γ :
 closedn_ctx k Γ -> subst_context values k Γ=Γ.
Proof.
 induction Γ as [|[na [b|] T s] Γ ih]; [reflexivity| |];
 rw closedn_ctx_cons subst_context_snoc; cbn; unfold test_decl,map_decl,subst_decl; cbn;
 intro valid; repeat rtoProp; rw ih; try assumption;
 unfold snoc,map_decl; cbn; repeat f_equal; apply subst_closedn; eapply closed_upwards; eauto; lia.
Qed.
Lemma nested_substitution_inst_case_context values k parameters u Γ :
 closedn_ctx #|parameters| Γ ->
 subst_context values k(inst_case_context parameters u Γ)=
 inst_case_context(map(subst values k)parameters)u Γ.
Proof.
 intro closed. unfold inst_case_context. rw nested_substitution_context_compose.
 rw map_rev. f_equal. apply nested_substitution_context_closed.
 rw closedn_subst_instance_context.
 eapply closedn_ctx_upwards; [exact closed|]. rw List.length_rev. lia.
Qed.

Lemma nested_substitution_iota values offset ind md cd npar p args br :
 #|args|=npar+context_assumptions cd.(cstr_args) ->
 #|p.(pparams)|=md.(ind_npars) ->
 closedn_ctx md.(ind_npars)(cstr_branch_context ind md cd) ->
 #|br.(bcontext)|=#|cd.(cstr_args)| ->
 subst values offset(positivity_iota_red ind md cd npar p args br)=
 positivity_iota_red ind md cd npar (map_predicate_k id(subst values)offset p)
  (map(subst values offset)args) (map_branch_k(subst values)id offset br).
Proof.
 intros count params closed binders. unfold positivity_iota_red.
 rw nested_substitution_iota_context.
 1:{ unfold pre_case_branch_context_gen. rw inst_case_context_assumptions
     cstr_branch_context_assumptions length_skipn count. lia. }
 cbn -[expand_lets pre_case_branch_context_gen]. rw -skipn_map. f_equal. f_equal.
 - unfold pre_case_branch_context_gen.
   apply nested_substitution_inst_case_context. now rw params.
 - unfold pre_case_branch_context_gen. rw inst_case_context_length cstr_branch_context_length binders.
   reflexivity.
Qed.

Definition nested_subst_definitions values k (defs:mfixpoint) :=
 map(map_def(subst values k)(subst values(#|defs|+k)))defs.
Lemma nested_substitution_fix_subst values k defs :
 map(subst values k)(fix_subst defs)=fix_subst(nested_subst_definitions values k defs).
Proof.
 unfold fix_subst. change #|nested_subst_definitions values k defs| with
 #|map(map_def(subst values k)(subst values(#|defs|+k)))defs|. rw length_map.
 generalize #|defs|. intro n. induction n; cbn; [reflexivity|]. now rw IHn.
Qed.
Lemma nested_substitution_cofix_subst values k defs :
 map(subst values k)(cofix_subst defs)=cofix_subst(nested_subst_definitions values k defs).
Proof.
 unfold cofix_subst. change #|nested_subst_definitions values k defs| with
 #|map(map_def(subst values k)(subst values(#|defs|+k)))defs|. rw length_map.
 generalize #|defs|. intro n. induction n; cbn; [reflexivity|]. now rw IHn.
Qed.
Lemma nested_substitution_unfold_fix values k defs idx narg body :
 unfold_fix defs idx=Some(narg,body) ->
 unfold_fix(nested_subst_definitions values k defs)idx=Some(narg,subst values k body).
Proof.
 unfold unfold_fix,nested_subst_definitions. rw nth_error_map.
 destruct(nth_error defs idx) as [d|]; [|discriminate].
 intro same. injection same as <- <-. cbn. rw distr_subst fix_subst_length.
 now rw nested_substitution_fix_subst.
Qed.
Lemma nested_substitution_unfold_cofix values k defs idx narg body :
 unfold_cofix defs idx=Some(narg,body) ->
 unfold_cofix(nested_subst_definitions values k defs)idx=Some(narg,subst values k body).
Proof.
 unfold unfold_cofix,nested_subst_definitions. rw nth_error_map.
 destruct(nth_error defs idx) as [d|]; [|discriminate].
 intro same. injection same as <- <-. cbn. rw distr_subst cofix_subst_length.
 now rw nested_substitution_cofix_subst.
Qed.
Lemma nested_substitution_telescope values offset t n na :
 telescope_binder n t=Some na ->
 telescope_binder n(subst values offset t)=Some na.
Proof. induction t in offset,n |- *; cbn; try discriminate.
 all: first [ apply IHt | solve [destruct n; cbn; [trivial|apply IHt2]] | apply IHt3 | apply IHt2 ].
Qed.
Lemma nested_substitution_fix_relevance values offset defs idx rel :
 fix_recursive_relevance defs idx=Some rel ->
 fix_recursive_relevance(nested_subst_definitions values offset defs)idx=Some rel.
Proof.
 unfold fix_recursive_relevance,nested_subst_definitions. rw nth_error_map.
 destruct(nth_error defs idx) as [d|]; cbn; [|discriminate].
 destruct(telescope_binder d.(rarg) d.(dtype)) as [na|] eqn:found; [|discriminate].
 rw (nested_substitution_telescope values offset _ _ _ found). trivial.
Qed.
Lemma nested_substitution_constructor_argument values offset n args :
 is_constructor n args=true -> is_constructor n(map(subst values offset)args)=true.
Proof.
 unfold is_constructor. rw nth_error_map. destruct(nth_error args n) as [t|]; cbn; [|discriminate].
 destruct t; cbn; try discriminate; reflexivity.
Qed.
Lemma nested_substitution_fix_spine_step Σ Γ t result values offset :
 positivity_step Σ Γ t result -> fix_spine(subst values offset t)=fix_spine t.
Proof.
 induction 1; cbn -[fix_spine mkApps]; try reflexivity.
 all: first [rw subst_mkApps !fix_spine_fix; reflexivity
            |rw !fix_spine_app; first [exact IHX|reflexivity]].
Qed.
Lemma nested_substitution_annot_update values offset (a:app_annot) t :
 map_annot_k(subst values)offset (mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) t)=
 mk_app_annot (map_annot_k(subst values)offset a).(aa_name)
  (map_annot_k(subst values)offset a).(aa_sdom) (map_annot_k(subst values)offset a).(aa_scod)
  (map_annot_k(subst values)offset a).(aa_dom) (map_annot_k(subst values)offset a).(aa_cod)
  (subst values offset t).
Proof. destruct a. reflexivity. Qed.

Section SubstitutionValues.
Context (values:list term) (offset:nat).
Lemma nested_substitution_upA_shape T s' x :
 ∑ T' r', subst values offset (tUpA T s' x) = tUpA T' r' (subst values offset x).
Proof. do 2 eexists. reflexivity. Qed.
Lemma nested_substitution_lambda_shape na sA sB A B b :
 ∑ na' sA' sB' A' B' b', subst values offset (tLambda na sA sB A B b) = tLambda na' sA' sB' A' B' b'.
Proof. do 6 eexists. reflexivity. Qed.
Lemma nested_substitution_fix_shape mfix idx args d : nth_error mfix idx = Some d ->
 ∑ mfix' args' d', (subst values offset (mkApps (tFix mfix idx) args) = mkApps (tFix mfix' idx) args') *
   ((nth_error mfix' idx = Some d') * ((d'.(rarg) = d.(rarg)) * (#|args'| = #|args|))).
Proof.
 intro nth. rw subst_mkApps. cbn -[mkApps].
 eexists _, _, _. split; [reflexivity|]. split; [rw nth_error_map nth; reflexivity|].
 split; [reflexivity|now rw length_map].
Qed.
Lemma nested_substitution_cofix_shape mfix idx args :
 ∑ mfix' args', subst values offset (mkApps (tCoFix mfix idx) args) = mkApps (tCoFix mfix' idx) args'.
Proof. rw subst_mkApps. cbn -[mkApps]. do 2 eexists. reflexivity. Qed.
Lemma nested_substitution_construct_shape ind k u args :
 ∑ ind' u' args', subst values offset (tConstruct ind k u args) = tConstruct ind' k u' args'.
Proof. do 3 eexists. reflexivity. Qed.
Lemma nested_substitution_pos_lift_value t :
 pos_lift_value t = true -> pos_lift_value (subst values offset t) = true.
Proof.
 exact (value_map_lift _ nested_substitution_upA_shape nested_substitution_lambda_shape
   nested_substitution_fix_shape nested_substitution_cofix_shape nested_substitution_construct_shape t).
Qed.
Lemma nested_substitution_pos_cofix_value t :
 pos_cofix_value t = true -> pos_cofix_value (subst values offset t) = true.
Proof.
 exact (value_map_cofix _ nested_substitution_upA_shape nested_substitution_lambda_shape
   nested_substitution_fix_shape nested_substitution_cofix_shape nested_substitution_construct_shape t).
Qed.
Lemma nested_substitution_pos_elim_value t :
 pos_elim_value t = true -> pos_elim_value (subst values offset t) = true.
Proof.
 exact (value_map_elim _ nested_substitution_upA_shape nested_substitution_lambda_shape
   nested_substitution_fix_shape nested_substitution_cofix_shape nested_substitution_construct_shape t).
Qed.
End SubstitutionValues.

Section Reduction.
Context (Σ:global_env_ext) (values:list term) (offset:nat).
(** The source carries the reduction metadata, in any environment: what is
    read is that every arity lift stores a pushable arity, without which a
    substitution could turn a dropped lift into a pushed one (TO_REVIEW note
    104). *)
Theorem nested_positivity_step_substitution (Σ0:global_env) Γ t result :
 positivity_step Σ Γ t result -> nested_reduction_metadata Σ0 t ->
 positivity_step Σ Γ (subst values offset t) (subst values offset result).
Proof.
 induction 1 as [na sA sB A B na' sA' sB' A' B' b a
 |na sB b B t T
 |c decl body u lookup has_body bodyclosed
 |ci k u args p brs br md body cd lookup relevant ctor branch count params closed binders
 |p u pars s defs idx args narg fn unfolds
 |p u pars s args u' arg found
 |defs idx args narg fn fixrel unfolds constructor
 |defs idx pre a suffix a' narg fn fixrel unfolds count step ih
 |na sA sB A B s s' f a
 |ci p s s' c brs md body lookup relevant
 |p u pars s0 s s' c
 |defs idx pre a suffix s s' x narg fn fixrel unfolds count harg
 |na sA sB A B head head' a notfix step ih
 |ci p c c' brs md body lookup relevant step ih
 |p u pars s c c' step ih
 |T s' g0 g' step ih
 |na sA sB A B T na' sA' sB' A' B' s s' g0 a core concl value
 |na sA sB A B T s' g0 a unpush value
 |ci p T s' c brs md idecl lookup relevant value
 |p u pars s0 T s' c value
 |defs idx pre a suffix T s' x narg fn fixrel unfolds count harg value
 |T s' s1 s2 g
 |na sA sB A B T na' sA' sB' A' B' s s' f a core concl value]; intro valid.
 - cbn. rw distr_subst. cbn. apply pos_beta.
 - cbn. rw distr_subst. cbn. apply pos_zeta.
 - cbn -[subst_instance]. rw subst_closedn.
   + rw closedn_subst_instance. eapply closed_upwards; [exact bodyclosed|lia].
   + eapply pos_delta; eassumption.
 - rw nested_substitution_iota; try eassumption. cbn -[positivity_iota_red].
   eapply pos_iota; try eassumption.
   + rw nth_error_map branch. reflexivity.
   + now rw length_map.
   + now rw length_map.
 - cbn -[mkApps]. rw !subst_mkApps. cbn -[mkApps].
   eapply pos_cofix_proj. now apply nested_substitution_unfold_cofix.
 - cbn. apply pos_proj. now rw nth_error_map found.
 - rw !subst_mkApps. cbn -[mkApps]. eapply pos_fix.
   + now apply nested_substitution_fix_relevance.
   + now apply nested_substitution_unfold_fix.
   + change(is_constructor narg(map aa_arg(map(map_annot_k(subst values)offset)args))=true).
     rw map_map -(map_map aa_arg (subst values offset) args).
     now apply nested_substitution_constructor_argument.
 - rw !subst_mkApps. cbn -[mkApps]. rw !map_app. cbn -[mkApps].
   rw (nested_substitution_annot_update values offset a a').
   eapply pos_fix_arg with (pre:=map(map_annot_k(subst values)offset)pre)
    (a:=map_annot_k(subst values)offset a) (suffix:=map(map_annot_k(subst values)offset)suffix).
   + now apply nested_substitution_fix_relevance.
   + now apply nested_substitution_unfold_fix.
   + now rw length_map.
   + apply ih. rw nested_reduction_metadata_spine in valid. apply andb_and in valid as [_ arguments].
     rw forallb_app in arguments. cbn in arguments. apply andb_and in arguments as [_ rest].
     now apply andb_and in rest as [argument _].
 - cbn. apply pos_up_app.
 - cbn. eapply pos_up_case; eassumption.
 - cbn. apply pos_up_proj.
 - rw !subst_mkApps. cbn -[mkApps]. rw !map_app. cbn -[mkApps].
   rw (nested_substitution_annot_update values offset a x).
   eapply pos_up_fix_arg with (pre:=map(map_annot_k(subst values)offset)pre)
    (a:=map_annot_k(subst values)offset a) (suffix:=map(map_annot_k(subst values)offset)suffix).
   + now apply nested_substitution_fix_relevance.
   + now apply nested_substitution_unfold_fix.
   + now rw length_map.
   + destruct a; cbn in harg |- *. rw harg. reflexivity.
 - cbn. apply pos_step_app.
   + rw (nested_substitution_fix_spine_step _ _ _ _ values offset step). exact notfix.
   + apply ih. cbn [nested_reduction_metadata] in valid. now apply andb_and in valid as [head_valid _].
 - cbn. eapply pos_step_case; [eassumption|eassumption|]. apply ih.
   cbn [nested_reduction_metadata] in valid. apply andb_and in valid as [_ rest].
   apply andb_and in rest as [main _]. now apply andb_and in main as [_ child].
 - cbn. apply pos_step_proj. apply ih. exact valid.
 - cbn. apply pos_step_upA. apply ih.
   cbn [nested_reduction_metadata] in valid. now apply andb_and in valid as [_ body].
 - assert (shape : arity_concl (arity_core T) = Some s) by (rw core; exact concl).
   unfold subst1.
   rw (PCUICSigmaCalculus.subst_up_at values offset _ s s' _
        (PCUICSigmaCalculus.subst_arity_concl [a] 0 _ _ concl)).
   rw distr_subst. cbn -[up_at]. eapply pos_upA_beta.
   + rw (arity_core_subst values offset T s shape) core. reflexivity.
   + exact (PCUICSigmaCalculus.subst_arity_concl values (S offset) _ _ concl).
   + exact (nested_substitution_pos_lift_value values offset _ value).
 - exfalso. cbn [nested_reduction_metadata] in valid. apply andb_and in valid as [lifted _].
   apply andb_and in lifted as [push _]. rw unpush in push. discriminate push.
 - cbn. eapply pos_upA_case; [eassumption|eassumption|].
   exact (nested_substitution_pos_elim_value values offset _ value).
 - cbn. apply pos_upA_proj. exact (nested_substitution_pos_elim_value values offset _ value).
 - rw !subst_mkApps. cbn -[mkApps]. rw !map_app. cbn -[mkApps].
   rw (nested_substitution_annot_update values offset a x).
   eapply pos_upA_fix_arg with (pre:=map(map_annot_k(subst values)offset)pre)
    (a:=map_annot_k(subst values)offset a) (suffix:=map(map_annot_k(subst values)offset)suffix).
   + now apply nested_substitution_fix_relevance.
   + now apply nested_substitution_unfold_fix.
   + now rw length_map.
   + destruct a; cbn in harg |- *. rw harg. reflexivity.
   + exact (nested_substitution_pos_elim_value values offset _ value).
 - cbn. apply pos_upA_up.
 - assert (shape : arity_concl (arity_core T) = Some s) by (rw core; exact concl).
   unfold subst1.
   rw (PCUICSigmaCalculus.subst_up_at values offset _ s s' _
        (PCUICSigmaCalculus.subst_arity_concl [a] 0 _ _ concl)).
   rw distr_subst. cbn -[up_at]. eapply pos_upA_cofix.
   + rw (arity_core_subst values offset T s shape) core. reflexivity.
   + exact (PCUICSigmaCalculus.subst_arity_concl values (S offset) _ _ concl).
   + exact (nested_substitution_pos_cofix_value values offset _ value).
Qed.
End Reduction.

End PCUICNestedPositivitySubstitutionReduction.
Export PCUICNestedPositivitySubstitutionReduction.

(** * PCUICNestedPositivityBinderNormalization *)

(** Positivity is preserved by selected head reductions and their compatible
    closure through product and lambda binders, including composition. Context
    transport handles changed domains without typing symbolic fields. The
    relation does not descend inside inductive arguments or annotation caches. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction.
Import PCUICNestedPositivitySpec.

Module PCUICNestedPositivityBinderNormalization.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_absent_product_parts kn Γ na sa sb A B :
 no_block_occ kn Γ(tProd na sa sb A B) ->
 no_block_occ kn Γ A * no_block_occ kn(vass na sa A::Γ)B.
Proof.
 unfold no_block_occ. cbn. intro absent. repeat rtoProp. split; apply andb_and; split; assumption.
Qed.
Section Inversion.
Context {cf:checker_flags}(Σ:global_env_ext) (kn:kername)(md:mutual_inductive_body).
Lemma nested_positive_argument_product_inv heads Γ t
 (positive:nested_positive_argument Σ kn md heads Γ t) :
 forall na sa sb A B, t=tProd na sa sb A B ->
 no_block_occ kn Γ A * nested_positive_argument Σ kn md heads(vass na sa A::Γ)B.
Proof.
 revert heads Γ t positive. fix invert 4.
 intros heads Γ t positive na sa sb A B same.
 destruct positive as [heads Γ t absent|heads Γ args ind body count absent current|
 heads Γ na0 sa0 sb0 A0 B0 absent positive|heads Γ na0 s b A0 B0 T positive|
 heads Γ t reduct reduced positive|heads Γ ind u args active absent|
 heads Γ ind u args container body nrec declared singleton independent zero foreign parameters bound count absent closed fields|
 heads Γ s s' A0 positive|heads Γ upT ups upf positive];
 try discriminate same.
 - subst t. destruct(nested_absent_product_parts _ _ _ _ _ _ _ absent) as [domain body].
   split; [exact domain|now apply npa_closed].
 - inversion same; subst. split; assumption.
 - change(positivity_reduction Σ Γ t reduct) in reduced.
   destruct reduced as [t|t middle reduct step rest].
   + exact(invert _ _ _ positive _ _ _ _ _ same).
   + rw same in step. exfalso. exact(@step_shape Σ Γ _ _ step).
Qed.
Lemma nested_positive_container_product_inv heads Γ marker u t
 (positive:nested_positive_container Σ kn md heads Γ marker u t) :
 forall na sa sb A B, t=tProd na sa sb A B ->
 nested_positive_argument Σ kn md heads Γ A *
 nested_positive_container Σ kn md heads(vass na sa A::Γ)marker u B.
Proof.
 revert heads Γ marker u t positive. fix invert 6.
 intros heads Γ marker u t positive na sa sb A B same.
 destruct positive as [heads Γ marker u args absent|
 heads Γ marker u na0 sa0 sb0 A0 B0 domain body|
 heads Γ marker u na0 s b A0 B0 T positive|
 heads Γ marker u t reduct reduced positive]; try discriminate same.
 - inversion same; subst. split; assumption.
 - change(positivity_reduction Σ Γ t reduct) in reduced.
   destruct reduced as [t|t middle reduct step rest].
   + exact(invert _ _ _ _ _ positive _ _ _ _ _ same).
   + rw same in step. exfalso. exact(@step_shape Σ Γ _ _ step).
Qed.
End Inversion.

Section LambdaInversions.
Context {cf:checker_flags}(Σ:global_env_ext)(kn:kername)(md:mutual_inductive_body).
Lemma nested_positive_argument_lambda_absent : forall heads Γ t,
 nested_positive_argument Σ kn md heads Γ t ->
 forall na sa sb A B b, t=tLambda na sa sb A B b -> no_block_occ kn Γ t.
Proof.
 fix invert 4. intros heads Γ t positive na sa sb A B b same.
 destruct positive as [heads Γ t absent|heads Γ args ind body count absent current|
 heads Γ na0 sa0 sb0 A0 B0 absent positive|heads Γ na0 s value A0 B0 T positive|
 heads Γ t reduct reduced positive|heads Γ ind u args active absent|
 heads Γ ind u args container body nrec declared singleton independent zero foreign parameters bound count absent closed fields|
 heads Γ s s' A0 positive|heads Γ upT ups upf positive];
 try discriminate same.
 - exact absent.
 - change(positivity_reduction Σ Γ t reduct) in reduced. destruct reduced as [t|t middle reduct step rest].
   + exact(invert _ _ _ positive _ _ _ _ _ _ same).
   + rw same in step. exfalso. exact(@step_shape Σ Γ _ _ step).
Qed.
Lemma nested_positive_container_not_lambda : forall heads Γ marker u t,
 nested_positive_container Σ kn md heads Γ marker u t ->
 forall na sa sb A B b, t=tLambda na sa sb A B b -> False.
Proof.
 fix invert 6. intros heads Γ marker u t positive na sa sb A B b same.
 destruct positive as [heads Γ marker u args absent|
 heads Γ marker u na0 sa0 sb0 A0 B0 domain body|
 heads Γ marker u na0 s value A0 B0 T positive|
 heads Γ marker u t reduct reduced positive]; try discriminate same.
 change(positivity_reduction Σ Γ t reduct) in reduced. destruct reduced as [t|t middle reduct step rest].
 - exact(invert _ _ _ _ _ positive _ _ _ _ _ _ same).
 - rw same in step. exact(@step_shape Σ Γ _ _ step).
Qed.
End LambdaInversions.

(** Compatible closure through product domains/codomains and lambda
    domains/bodies. Lambda codomain caches stay fixed, matching abstraction's
    traversal. Composition allows repeated normalization under nested binders. *)
Inductive nested_binder_reduction (Σ:global_env_ext) : context -> term -> term -> Type :=
| nbr_head Γ t u : positivity_reduction Σ Γ t u -> nested_binder_reduction Σ Γ t u
| nbr_product Γ na sa sb A A' B B' :
 nested_binder_reduction Σ Γ A A' ->
 nested_binder_reduction Σ(vass na sa A::Γ)B B' ->
 nested_binder_reduction Σ Γ(tProd na sa sb A B)(tProd na sa sb A' B')
| nbr_lambda Γ na sa sb A A' B b b' :
 nested_binder_reduction Σ Γ A A' ->
 nested_binder_reduction Σ(vass na sa A::Γ)b b' ->
 nested_binder_reduction Σ Γ(tLambda na sa sb A B b)(tLambda na sa sb A' B b')
| nbr_trans Γ t u v : nested_binder_reduction Σ Γ t u ->
 nested_binder_reduction Σ Γ u v -> nested_binder_reduction Σ Γ t v.
Section Compatible.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(kn:kername)(md:mutual_inductive_body)
 (fresh:lookup_env Σ kn=None).
Lemma nested_binder_reduction_closed Γ t u
 (reduced:nested_binder_reduction Σ Γ t u) : forall k, closedn k t -> closedn k u.
Proof.
 induction reduced; intros k closed.
 - eapply positivity_reduction_closed; eassumption.
 - cbn in closed |- *. apply andb_and in closed as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - cbn in closed |- *. apply andb_and in closed as [parts body].
   apply andb_and in parts as [domain codomain].
   apply andb_and; split; [apply andb_and; split; [now apply IHreduced1|exact codomain]|now apply IHreduced2].
 - apply IHreduced2. now apply IHreduced1.
Qed.
(** Binder reduction never introduces an occurrence of an undeclared name
    (unfolding only exposes declared constants). *)
Lemma nested_no_ind_occ_binder_reduction name (missing:lookup_env Σ name=None) Γ t u
 (reduced:nested_binder_reduction Σ Γ t u) : no_ind_occ name t -> no_ind_occ name u.
Proof.
 induction reduced; intro absent.
 - eapply (nested_no_ind_occ_reduction wfΣ name missing); eassumption.
 - cbn in absent |- *. apply andb_and in absent as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - cbn in absent |- *. apply andb_and in absent as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - apply IHreduced2. now apply IHreduced1.
Qed.
Lemma nested_binder_reduction_noccur Γ t u
 (reduced:nested_binder_reduction Σ Γ t u) : forall k n, noccur_plain k n t -> noccur_plain k n u.
Proof.
 induction reduced; intros k n free.
 - eapply PCUICNestedPositivityPlainOccurrence.positivity_reduction_noccur; eassumption.
 - cbn in free |- *. apply andb_and in free as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - cbn in free |- *. apply andb_and in free as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - apply IHreduced2. now apply IHreduced1.
Qed.
Lemma nested_binder_reduction_absent Γ t u
 (reduced:nested_binder_reduction Σ Γ t u) : no_ind_occ kn t -> no_ind_occ kn u.
Proof. exact (nested_no_ind_occ_binder_reduction kn fresh Γ t u reduced). Qed.
Lemma nested_binder_reduction_block_absent Γ t u
 (reduced:nested_binder_reduction Σ Γ t u) : no_block_occ kn Γ t -> no_block_occ kn Γ u.
Proof.
 unfold no_block_occ. intro absent. apply andb_and in absent as [closed free].
 apply andb_and; split; [eapply nested_binder_reduction_closed|eapply nested_binder_reduction_absent]; eassumption.
Qed.
Theorem nested_positive_argument_binders Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall heads, nested_positive_argument Σ kn md heads Γ t -> nested_positive_argument Σ kn md heads Γ u.
Proof.
 induction reduced; intros heads positive.
 - eapply nested_positive_argument_reduction; eassumption.
 - destruct(nested_positive_argument_product_inv Σ kn md _ _ _ positive _ _ _ _ _ eq_refl)
   as [domain body]. apply npa_product.
   + eapply nested_binder_reduction_block_absent; eassumption.
   + eapply nested_positive_argument_context; [now apply IHreduced2|reflexivity|].
     constructor; [|apply nested_occurrence_context_refl]. split; [split|exact I]; cbn.
     * intros name undeclared absent. eapply nested_no_ind_occ_binder_reduction; eassumption.
     * intros k n free. eapply nested_binder_reduction_noccur; eassumption.
 - apply npa_closed. eapply nested_binder_reduction_block_absent.
   + apply nbr_lambda; eassumption.
   + eapply nested_positive_argument_lambda_absent; [exact positive|reflexivity].
 - apply IHreduced2. now apply IHreduced1.
Qed.
Theorem nested_positive_container_binders Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall heads marker instance, nested_positive_container Σ kn md heads Γ marker instance t ->
 nested_positive_container Σ kn md heads Γ marker instance u.
Proof.
 induction reduced; intros heads marker instance positive.
 - eapply nested_positive_container_reduction; eassumption.
 - destruct(nested_positive_container_product_inv Σ kn md _ _ _ _ _ positive _ _ _ _ _ eq_refl)
   as [domain body]. apply npc_product.
   + eapply nested_positive_argument_binders; eassumption.
   + eapply nested_positive_container_context; [now apply IHreduced2|reflexivity|].
     constructor; [|apply nested_occurrence_context_refl]. split; [split|exact I]; cbn.
     * intros name undeclared absent. eapply nested_no_ind_occ_binder_reduction; eassumption.
     * intros k n free. eapply nested_binder_reduction_noccur; eassumption.
 - exfalso. eapply nested_positive_container_not_lambda; [exact positive|reflexivity].
 - apply IHreduced2. now apply IHreduced1.
Qed.
Lemma nested_positive_constructor_product_inv i Γ t
 (positive:nested_positive_constructor Σ kn md i Γ t) :
 forall na sa sb A B, t=tProd na sa sb A B ->
 nested_positive_argument Σ kn md [] Γ A * nested_positive_constructor Σ kn md i(vass na sa A::Γ)B.
Proof. intros na sa sb A B same. destruct positive; inversion same; subst. split; assumption. Qed.
Theorem nested_positive_constructor_binders Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall i, nested_positive_constructor Σ kn md i Γ t -> nested_positive_constructor Σ kn md i Γ u.
Proof.
 induction reduced; intros i positive.
 - eapply nested_positive_constructor_reduction; eassumption.
 - destruct(nested_positive_constructor_product_inv _ _ _ positive _ _ _ _ _ eq_refl)
   as [domain body]. apply npc_outer_product.
   + eapply nested_positive_argument_binders; eassumption.
   + eapply nested_positive_constructor_context; [now apply IHreduced2|reflexivity|].
     constructor; [|apply nested_occurrence_context_refl]. split; [split|exact I]; cbn.
     * intros name undeclared absent. eapply nested_no_ind_occ_binder_reduction; eassumption.
     * intros k n free. eapply nested_binder_reduction_noccur; eassumption.
 - inversion positive.
 - apply IHreduced2. now apply IHreduced1.
Qed.
End Compatible.
End PCUICNestedPositivityBinderNormalization.
Export PCUICNestedPositivityBinderNormalization.

(** * PCUICNestedPositivityReductionMetadata *)

(** Computational metadata for symbolic nested fields: constructor applications
    have their declared arity and cases have consistent elimination metadata.
    Typing establishes the invariant. Reduction, abstraction, universe and
    parameter instantiation preserve it without typing the symbolic outputs. *)
Import DepElim.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICInduction PCUICLiftSubst PCUICCases PCUICWeakeningEnvTyp PCUICCompletion PCUICPositivityReduction PCUICGuardSpecification.
Import PCUICUnivSubstitutionConv.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Import Lia.

Module PCUICNestedPositivityReductionMetadata.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
#[local] Arguments arity_pushable : simpl never.
Definition nested_constructor_signature (Σ:global_env) (signature:nested_head_signature) :=
 forall ind c, signature ind(Some c)=nested_declared_signature Σ ind(Some c).
Lemma nested_constructor_signature_add Σ signature marker arity
 (valid:nested_constructor_signature Σ signature) :
 nested_constructor_signature Σ (nested_signature_add signature marker arity).
Proof. intros ind c. unfold nested_signature_add. cbn. rw andb_false_r. exact(valid ind c). Qed.

Lemma nested_reduction_metadata_lift Σ t n k :
 nested_reduction_metadata Σ(lift n k t)=nested_reduction_metadata Σ t.
Proof.
 revert k; induction t using term_forall_list_ind; intro k; cbn in *;
 autorewrite with map; try rw ?length_map; unfold shiftf,map_def,test_def in *; cbn in *;
 try solve [solve_all; try easy; repeat progress(f_equal; solve_all)];
 try solve [rw arity_pushable_lift; f_equal; auto].
 unfold nested_case_head_metadata. cbn. rw length_map.
 repeat progress(f_equal; solve_all).
Qed.
Lemma nested_reduction_metadata_subst Σ t values k :
 nested_reduction_metadata Σ t -> forallb(nested_reduction_metadata Σ) values ->
 nested_reduction_metadata Σ(subst values k t).
Proof.
 intros original replacements. induction t in k,original |- * using term_forall_list_ind;
 cbn in *; autorewrite with map; try rw ?length_map;
 unfold shiftf,map_def,test_def in *;
 repeat(rtoProp; cbn in *; solve_all); try easy;
 try solve [now apply arity_pushable_subst].
 - destruct(Nat.leb k n); [|reflexivity]. destruct(nth_error values(n-k)) eqn:selected; [|reflexivity].
   rw nested_reduction_metadata_lift. exact(nth_error_all selected replacements).
 - unfold nested_case_head_metadata in *. cbn. rw length_map. assumption.
Qed.




Lemma nested_arities_constructor_signature (Σ:global_env_ext) kn md (fresh:lookup_env Σ kn=None) :
 nested_constructor_signature Σ.1 (nested_declared_signature(arities_env Σ kn md).1).
Proof.
 intros ind c. unfold nested_declared_signature,lookup_constructor,lookup_constructor_gen,
  lookup_inductive_gen,lookup_minductive_gen.
 change(lookup_env(arities_env Σ kn md).1 ind.(inductive_mind)) with
  (if eqb ind.(inductive_mind) kn then Some(InductiveDecl(arities_decl md)) else lookup_env Σ ind.(inductive_mind)).
 destruct(eqb_spec ind.(inductive_mind) kn) as [same|other]; [|reflexivity].
 rw same fresh. cbn[arities_decl ind_bodies]. rw nth_error_map.
 destruct(nth_error md.(ind_bodies) ind.(inductive_ind)); cbn[option_map arities_body ind_ctors]; [|reflexivity].
 destruct c; reflexivity.
Qed.

Lemma nested_reduction_metadata_instance Σ t u :
 nested_reduction_metadata Σ t -> nested_reduction_metadata Σ(subst_instance u t).
Proof.
 induction t using term_forall_list_ind; intro valid; cbn in *;
 autorewrite with map; try rw ?length_map; unfold map_def,test_def in *;
 try solve[repeat(rtoProp; cbn in *; solve_all); try easy];
 try solve[apply andb_and in valid as [push body]; rw nested_instance_arity_pushable push; cbn; auto].
 apply andb_and in valid as [head_valid children]. apply andb_and; split.
 - unfold nested_case_head_metadata in *. cbn.
   match goal with |- context[lookup_inductive Σ ?ind] =>
    destruct(lookup_inductive Σ ind) as [[md body]|]
   end; [|discriminate].
   destruct body.(ind_kelim) in head_valid |- *; [|discriminate].
   apply andb_and in head_valid as [main count]. apply andb_and in main as [npars instance].
   apply eqb_eq in instance. rw length_map npars count andb_true_r andb_true_l.
   rw -subst_instance_two_instance instance. apply eqb_refl.
 - repeat(rtoProp; cbn in *; solve_all); try easy.
Qed.

Lemma nested_case_head_metadata_valid {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {Σ:global_env_ext}(wfΣ:wf Σ) ci p md body
 (declared:declared_inductive Σ ci.(ci_ind) md body)
 (npars:md.(ind_npars)=ci.(ci_npar))(shape:wf_predicate md body p)
 (instance:consistent_instance_ext Σ md.(ind_universes) p.(puinst))
 (eliminable:body.(ind_kelim)<>None) :
 nested_case_head_metadata Σ.1 ci p.
Proof.
 unfold nested_case_head_metadata.
 pose proof(declared_inductive_lookup_gen(declared_inductive_to_gen(wfΣ:=wfΣ) declared)) as lookup.
 change(lookup_inductive Σ.1 ci.(ci_ind)=Some(md,body)) in lookup.
 rw lookup. destruct body.(ind_kelim); [|contradiction]. rw npars. destruct shape as [parameters names].
 rw parameters npars Nat.eqb_refl andb_true_l andb_true_r.
 rw (subst_instance_id_mdecl _ _ _ instance). apply eqb_refl.
Qed.

Lemma nested_ctx_inst_reduction_metadata {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{Σ:global_env_ext} Γ args Δ
 (inputs:ctx_inst (Prop_conj typing (fun Σ Γ t T=>nested_reduction_metadata Σ.1 t) Σ) Γ args Δ) :
 forallb(nested_reduction_metadata Σ.1) args.
Proof.
 induction inputs as [|na s A a args Δ [typed valid] inputs ih|na s b A args Δ inputs ih];
 cbn; [reflexivity| |exact ih]. now rw valid ih.
Qed.
Lemma nested_local_env_reduction_metadata {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{Σ:global_env_ext} Γ
 (local:All_local_env(fun Γ j=>lift_wfb_term(nested_reduction_metadata Σ.1) j) Γ) :
 test_context(nested_reduction_metadata Σ.1) Γ.
Proof.
 induction local as [|Γ na s A local ih data|Γ na s b A local ih data];
 cbn; [reflexivity| |]; rw ih; exact data.
Qed.
Lemma typing_reduction_metadata {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} :
 env_prop (fun Σ Γ t T=>nested_reduction_metadata Σ.1 t)
  (fun Σ Γ j=>lift_wfb_term(nested_reduction_metadata Σ.1) j)
  (fun Σ Γ=>test_context(nested_reduction_metadata Σ.1) Γ).
Proof.
 apply typing_ind_env; intros * wfΣ Γ wfΓ *; intros;
 try solve[eapply nested_reduction_metadata_upA; eassumption];
 unfold lift_wfb_term in *; cbn in *;
 try solve[repeat(rtoProp; cbn in *; solve_all); intuition auto].
 - destruct X as (term_conj & s & [typed_ty valid_ty] & conditions).
   apply andb_and; split; [|exact valid_ty].
   destruct j_term as [tm|]; cbn in term_conj |- *; [exact term_conj.2|reflexivity].
 - eapply nested_local_env_reduction_metadata; eassumption.
 - eapply nested_ctx_inst_reduction_metadata; eassumption.
 - apply andb_and; split.
   + unfold nested_head_count.
     pose proof(nested_declared_signature_models wfΣ) as models.
     rw (models.2 _ _ _ _ _ u isdecl). apply Nat.eqb_eq. exact(ctx_inst_length X0).
   + eapply nested_ctx_inst_reduction_metadata; eassumption.
 - pose proof(arguments:=nested_ctx_inst_reduction_metadata Γ _ _ X2).
   rw forallb_app in arguments. apply andb_and in arguments as [parameters indices_valid].
   assert(branches:forallb(fun br=>nested_reduction_metadata Σ.1 br.(bbody)) brs).
   { apply All_forallb. eapply All2i_All_right; [exact X4|].
     intros idx cd br [alpha [context [[typed_body valid_body] typed_result]]]. exact valid_body. }
   assert(eliminable:idecl.(ind_kelim)<>None).
   { intro empty. rw empty in H5. discriminate. }
   pose proof(nested_case_head_metadata_valid wfΣ _ _ _ _ isdecl H0 H1 H2 eliminable) as head_valid.
   now rw head_valid parameters branches H7 H3.
 - solve_all. unfold on_def_type in a0; unfold on_def_body in b; cbn in a0,b.
   apply andb_and in b as [body ty]. unfold test_def. apply andb_and; split; assumption.
 - solve_all. unfold on_def_type in a0; unfold on_def_body in b; cbn in a0,b.
   apply andb_and in b as [body ty]. unfold test_def. apply andb_and; split; assumption.
 - destruct p as [tag []]; cbn in *; try reflexivity.
   depelim X0. rw hty hdef !andb_true_r. now apply All_forallb.
Qed.
Lemma nested_typed_reduction_metadata {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {Σ:global_env_ext}{Γ t T}(wfΣ:wf Σ)(typed:typing Σ Γ t T) : nested_reduction_metadata Σ.1 t.
Proof. exact(env_prop_typing typing_reduction_metadata Σ wfΣ Γ t T typed). Qed.

Lemma nested_telescope_reduction_metadata environment Γ s t :
 nested_reduction_metadata environment (it_mkProd_or_LetIn Γ s t) =
 (test_context (nested_reduction_metadata environment) Γ && nested_reduction_metadata environment t).
Proof.
 induction Γ as [|d Γ ih] in s,t |- *; [reflexivity|].
 change (nested_reduction_metadata environment (it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn d s)
   (mkProd_or_LetIn d s t)) = (test_context (nested_reduction_metadata environment) (d::Γ) && nested_reduction_metadata environment t)).
 rw ih. destruct d as [na [b|] A u]; cbn; unfold test_decl; cbn;
 destruct (test_context (nested_reduction_metadata environment) Γ), (nested_reduction_metadata environment A), (nested_reduction_metadata environment t);
 try destruct (nested_reduction_metadata environment b); reflexivity.
Qed.
Lemma nested_extended_subst_reduction_metadata environment Γ k :
 test_context (nested_reduction_metadata environment) Γ -> All (nested_reduction_metadata environment) (extended_subst Γ k).
Proof.
 induction Γ as [|[na [b|] A s] Γ ih] in k |- *; cbn; intro absent; [constructor| |];
 apply andb_and in absent as [tail head];
 unfold test_decl in head; cbn in head.
 - apply andb_and in head as [body domain]. constructor; [|now apply ih].
   apply nested_reduction_metadata_subst; [now rw nested_reduction_metadata_lift|]. apply All_forallb. now apply ih.
 - constructor; [reflexivity|now apply ih].
Qed.

Lemma nested_fold_context_reduction_metadata environment (F : nat -> term -> term) (Γ : context) :
 (forall k t, nested_reduction_metadata environment t -> nested_reduction_metadata environment (F k t)) ->
 test_context (nested_reduction_metadata environment) Γ ->
 test_context (nested_reduction_metadata environment) (fold_context_k F Γ).
Proof.
 intros preserves. induction Γ as [|[na [b|] A s] Γ ih]; intro absent;
 [reflexivity| |]; rw fold_context_k_snoc0; cbn in *;
 apply andb_and in absent as [tail head]; apply andb_and; split; try now apply ih;
 unfold test_decl, map_decl in *; cbn in *.
 - apply andb_and in head as [body typ]. apply andb_and; split; now apply preserves.
 - now apply preserves.
Qed.
Lemma nested_expand_context_reduction_metadata environment params Γ :
 test_context (nested_reduction_metadata environment) params -> test_context (nested_reduction_metadata environment) Γ ->
 test_context (nested_reduction_metadata environment) (expand_lets_ctx params Γ).
Proof.
 intros parameters source. unfold expand_lets_ctx, expand_lets_k_ctx, subst_context.
 apply nested_fold_context_reduction_metadata.
 - intros k t absent. apply nested_reduction_metadata_subst; [exact absent|].
   apply All_forallb. now apply nested_extended_subst_reduction_metadata.
 - unfold lift_context. apply nested_fold_context_reduction_metadata; [|exact source].
   intros k t absent. now rw nested_reduction_metadata_lift.
Qed.
Lemma nested_instance_context_reduction_metadata environment u (Γ : context) :
 test_context (nested_reduction_metadata environment) Γ ->
 test_context (nested_reduction_metadata environment) (subst_instance u Γ).
Proof.
 induction Γ as [|d Γ ih]; intro absent; [reflexivity|].
 change (is_true (test_context (nested_reduction_metadata environment) Γ@[u] &&
   test_decl (nested_reduction_metadata environment) (map_decl_su (subst_instance u) (subst_instance u) d))).
 apply andb_and in absent as [tail head]. apply andb_and; split; [exact (ih tail)|].
 destruct d as [na [b|] A s]; unfold test_decl, map_decl_su in *; cbn in *;
 try now apply nested_reduction_metadata_instance.
 apply andb_and in head as [body domain]. apply andb_and; split; now apply nested_reduction_metadata_instance.
Qed.


Section CheckedMetadata.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ).
Lemma nested_reduction_metadata_declared_constant c d b :
 declared_constant Σ c d -> d.(cst_body)=Some b -> nested_reduction_metadata Σ.1 b.
Proof.
 intros declared body. pose proof(on_declared_constant wfΣ declared) as checked.
 unfold on_constant_decl in checked. rw body in checked. cbn in checked.
 exact(env_prop_typing typing_reduction_metadata (Σ.1,d.(cst_universes)) wfΣ [] b _ checked.1.1).
Qed.
Lemma nested_reduction_metadata_declared_constructor_contexts ind md body cd c :
 declared_constructor Σ (ind,c) md body cd ->
 test_context(nested_reduction_metadata Σ.1) md.(ind_params) *
 test_context(nested_reduction_metadata Σ.1) cd.(cstr_args).
Proof.
 intro declared.
 destruct(on_declared_constructor(wfΣ:=wfΣ) declared) as [[oni onb] [s [selected checked]]].
 destruct declared as [[mind at_body] at_constructor].
 assert(nonempty:md.(ind_bodies)<>[]).
 { intro empty. pose proof at_body as found. rw empty in found; cbn in found;
   destruct(inductive_ind ind) in found; discriminate. }
 destruct checked.(on_ctype) as [_ [u [typed _]]].
 pose proof(typing_complete (Σ:=(Σ.1,md.(ind_universes))) wfΣ mind nonempty typed) as completed.
 pose proof(env_prop_typing typing_reduction_metadata (Σ.1,md.(ind_universes)) wfΣ [] _ _ completed) as valid.
 change(is_true(nested_reduction_metadata Σ.1 cd.(cstr_type))) in valid.
 rw checked.(cstr_eq) !nested_telescope_reduction_metadata in valid.
 apply andb_and in valid as [parameters valid]. apply andb_and in valid as [arguments _]. now split.
Qed.
End CheckedMetadata.

Lemma nested_reduction_metadata_expand_lets environment Γ t :
 test_context (nested_reduction_metadata environment) Γ -> nested_reduction_metadata environment t ->
 nested_reduction_metadata environment (expand_lets Γ t).
Proof.
 intros context source. unfold expand_lets,expand_lets_k. apply nested_reduction_metadata_subst.
 - now rw nested_reduction_metadata_lift.
 - apply All_forallb. now apply nested_extended_subst_reduction_metadata.
Qed.
Lemma nested_reduction_metadata_subst_context environment values k Γ :
 forallb (nested_reduction_metadata environment) values -> test_context (nested_reduction_metadata environment) Γ ->
 test_context (nested_reduction_metadata environment) (subst_context values k Γ).
Proof.
 intros replacements source. unfold subst_context. apply nested_fold_context_reduction_metadata; [|exact source].
 intros depth t typed. now apply nested_reduction_metadata_subst.
Qed.
Lemma nested_reduction_metadata_fix_subst environment defs :
 forallb (test_def (nested_reduction_metadata environment) (nested_reduction_metadata environment)) defs ->
 forallb (nested_reduction_metadata environment) (fix_subst defs).
Proof. intro valid. unfold fix_subst. generalize #|defs| as n. induction n; cbn; [reflexivity|]. now rw valid IHn. Qed.
Lemma nested_reduction_metadata_cofix_subst environment defs :
 forallb (test_def (nested_reduction_metadata environment) (nested_reduction_metadata environment)) defs ->
 forallb (nested_reduction_metadata environment) (cofix_subst defs).
Proof. intro valid. unfold cofix_subst. generalize #|defs| as n. induction n; cbn; [reflexivity|]. now rw valid IHn. Qed.
Lemma nested_reduction_metadata_unfold_fix environment defs idx n body :
 forallb (test_def (nested_reduction_metadata environment) (nested_reduction_metadata environment)) defs ->
 unfold_fix defs idx=Some(n,body) -> nested_reduction_metadata environment body.
Proof.
 intros valid unfolds. unfold unfold_fix in unfolds. destruct (nth_error defs idx) as [d|] eqn:found; [|discriminate].
 injection unfolds as count output. subst body. apply nested_reduction_metadata_subst.
 - pose proof (nth_error_all found (forallb_All _ _ valid)) as member. apply andb_and in member as [typ body]. exact body.
 - now apply nested_reduction_metadata_fix_subst.
Qed.
Lemma nested_reduction_metadata_unfold_cofix environment defs idx n body :
 forallb (test_def (nested_reduction_metadata environment) (nested_reduction_metadata environment)) defs ->
 unfold_cofix defs idx=Some(n,body) -> nested_reduction_metadata environment body.
Proof.
 intros valid unfolds. unfold unfold_cofix in unfolds. destruct (nth_error defs idx) as [d|] eqn:found; [|discriminate].
 injection unfolds as count output. subst body. apply nested_reduction_metadata_subst.
 - pose proof (nth_error_all found (forallb_All _ _ valid)) as member. apply andb_and in member as [typ body]. exact body.
 - now apply nested_reduction_metadata_cofix_subst.
Qed.
Section Checked.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ).
Lemma nested_reduction_metadata_iota ind md idecl cd c p args br npar :
 lookup_inductive Σ ind=Some(md,idecl) -> nth_error idecl.(ind_ctors) c=Some cd ->
 forallb (nested_reduction_metadata Σ.1) p.(pparams) ->
 forallb (nested_reduction_metadata Σ.1) args -> nested_reduction_metadata Σ.1 br.(bbody) ->
 nested_reduction_metadata Σ.1 (positivity_iota_red ind md cd npar p args br).
Proof.
 intros lookup constructor params arguments body.
 assert (declared:declared_constructor Σ (ind,c) md idecl cd).
 { apply declared_constructor_from_gen. split; [now apply lookup_inductive_declared_gen|exact constructor]. }
 destruct (nested_reduction_metadata_declared_constructor_contexts wfΣ _ _ _ _ _ declared) as [parameter_types field_types].
 unfold positivity_iota_red. apply nested_reduction_metadata_subst.
 - apply nested_reduction_metadata_expand_lets; [|exact body].
   unfold pre_case_branch_context_gen,inst_case_context,cstr_branch_context.
   apply nested_reduction_metadata_subst_context; [now rw forallb_rev|].
   apply nested_instance_context_reduction_metadata. now apply nested_expand_context_reduction_metadata.
 - rw forallb_rev. now apply forallb_skipn.
Qed.
Theorem nested_reduction_metadata_step Γ t result :
 positivity_step Σ Γ t result -> nested_reduction_metadata Σ.1 t -> nested_reduction_metadata Σ.1 result.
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
 |p u pars s c c' step ih
 |T s' g0 g' step ih
 |na sA sB A B T na' sA' sB' A' B' s s' g0 a core concl value
 |na sA sB A B T s' g0 a unpush value
 |ci p T s' c brs md idecl lookup relevant value
 |p u pars s0 T s' c value
 |defs idx pre a suffix T s' x narg fn fixrel unfolds count harg value
 |T s' s1 s2 g
 |na sA sB A B T na' sA' sB' A' B' s s' f a core concl value]; intro valid.
 - cbn in valid |- *. apply andb_and in valid as [lambda argument]. apply andb_and in lambda as [domain body].
   apply nested_reduction_metadata_subst; [exact body|]. cbn. now rw argument.
 - cbn in valid |- *. apply andb_and in valid as [definition body]. apply andb_and in definition as [value typ].
   apply nested_reduction_metadata_subst; [exact body|]. cbn. now rw value.
 - apply nested_reduction_metadata_instance. eapply nested_reduction_metadata_declared_constant; [exact wfΣ| |exact has_body].
   apply declared_constant_from_gen. exact lookup.
 - cbn in valid. apply andb_and in valid as [head_metadata valid]. apply andb_and in valid as [main branches].
   apply andb_and in main as [predicate scrutinee]. apply andb_and in predicate as [parameters return_type].
   apply andb_and in scrutinee as [constructor_count arguments].
   eapply nested_reduction_metadata_iota; try eassumption. exact (nth_error_all branch (forallb_All _ _ branches)).
 - cbn in valid |- *. rw nested_reduction_metadata_spine in valid. rw nested_reduction_metadata_spine.
   apply andb_and in valid as [definitions arguments]. cbn in definitions.
   apply andb_and; split; [eapply nested_reduction_metadata_unfold_cofix; eassumption|exact arguments].
 - cbn in valid. apply andb_and in valid as [constructor_count arguments].
   exact (nth_error_all found (forallb_All _ _ arguments)).
 - rw nested_reduction_metadata_spine in valid. rw nested_reduction_metadata_spine. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [eapply nested_reduction_metadata_unfold_fix; eassumption|exact arguments].
 - rw nested_reduction_metadata_spine in valid. rw nested_reduction_metadata_spine. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rw forallb_app in arguments. rw forallb_app. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; auto.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - rw nested_reduction_metadata_spine in valid. rw nested_reduction_metadata_spine. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rw forallb_app in arguments. rw forallb_app. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; [|exact suffix_valid].
   rw harg in argument. exact argument.
 - cbn in valid |- *. apply andb_and in valid as [head_valid arg_valid]. apply andb_and; split; auto.
 - cbn in valid |- *. repeat (rtoProp; cbn in *; solve_all); intuition auto.
 - cbn in valid |- *. now apply ih.
 - cbn [nested_reduction_metadata] in valid |- *. apply andb_and in valid as [push body].
   apply andb_and; split; [exact push|now apply ih].
 - cbn [nested_reduction_metadata] in valid. apply andb_and in valid as [lifted argument].
   apply andb_and in lifted as [push body]. unfold subst1.
   rw (nested_reduction_metadata_up_at Σ.1 _ s s' _ (PCUICSigmaCalculus.subst_arity_concl [a] 0 _ _ concl)).
   cbn [nested_reduction_metadata]. now rw body argument.
 - cbn [nested_reduction_metadata] in valid |- *. apply andb_and in valid as [lifted argument].
   apply andb_and in lifted as [push body]. now rw body argument.
 - cbn [nested_reduction_metadata] in valid |- *.
   apply andb_and in valid as [head_valid rest]. apply andb_and in rest as [main branches].
   apply andb_and in main as [predicate scrutinee]. apply andb_and in scrutinee as [push body].
   now rw head_valid predicate body branches.
 - cbn [nested_reduction_metadata] in valid |- *. now apply andb_and in valid as [push body].
 - rw nested_reduction_metadata_spine in valid. rw nested_reduction_metadata_spine. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rw forallb_app in arguments. rw forallb_app. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; [|exact suffix_valid].
   rw harg in argument. cbn [nested_reduction_metadata] in argument. now apply andb_and in argument as [push body].
 - cbn [nested_reduction_metadata] in valid |- *. exact valid.
 - cbn [nested_reduction_metadata] in valid. apply andb_and in valid as [lifted argument].
   apply andb_and in lifted as [push body]. unfold subst1.
   rw (nested_reduction_metadata_up_at Σ.1 _ s s' _ (PCUICSigmaCalculus.subst_arity_concl [a] 0 _ _ concl)).
   cbn [nested_reduction_metadata]. now rw body argument.
Qed.
Lemma nested_reduction_metadata_reduction Γ t result :
 positivity_reduction Σ Γ t result -> nested_reduction_metadata Σ.1 t -> nested_reduction_metadata Σ.1 result.
Proof. induction 1; intro valid; [exact valid|]. apply IHX. eapply nested_reduction_metadata_step; eassumption. Qed.

(** Substitution of a reduction chain: each step is substituted under the
    metadata of its source, which the chain preserves (TO_REVIEW note 104). *)
Theorem nested_positivity_reduction_substitution values offset Γ t result :
 positivity_reduction Σ Γ t result -> nested_reduction_metadata Σ.1 t ->
 positivity_reduction Σ Γ (subst values offset t) (subst values offset result).
Proof.
 induction 1; intro valid; [constructor|]. eapply pos_red_step.
 - eapply nested_positivity_step_substitution; eassumption.
 - apply IHX. eapply nested_reduction_metadata_step; eassumption.
Qed.
Theorem nested_positivity_reduction_constructor_instance Γ t result instance actual :
 positivity_reduction Σ Γ t result -> nested_reduction_metadata Σ.1 t ->
 positivity_reduction Σ Γ (nested_constructor_instance instance actual t)
  (nested_constructor_instance instance actual result).
Proof.
 intros steps valid. unfold nested_constructor_instance.
 apply nested_positivity_reduction_substitution; [now apply nested_positivity_reduction_instance|].
 now apply nested_reduction_metadata_instance.
Qed.
Lemma nested_positive_instantiated_argument_reduction kn (md:mutual_inductive_body)
 (fresh:lookup_env Σ kn=None) Δ Γ heads t result instance actual
 (steps:positivity_reduction Σ Δ t result) (valid:nested_reduction_metadata Σ.1 t)
 (positive:nested_positive_argument Σ kn md heads Γ(nested_constructor_instance instance actual t)) :
 nested_positive_argument Σ kn md heads Γ(nested_constructor_instance instance actual result).
Proof.
 eapply(nested_positive_argument_reduction wfΣ kn md fresh); [|exact positive].
 eapply positivity_reduction_context.
 exact(nested_positivity_reduction_constructor_instance Δ t result instance actual steps valid).
Qed.
Lemma nested_positive_instantiated_container_reduction kn (md:mutual_inductive_body)
 Δ Γ heads marker u t result instance actual
 (steps:positivity_reduction Σ Δ t result) (valid:nested_reduction_metadata Σ.1 t)
 (positive:nested_positive_container Σ kn md heads Γ marker u(nested_constructor_instance instance actual t)) :
 nested_positive_container Σ kn md heads Γ marker u(nested_constructor_instance instance actual result).
Proof.
 eapply(nested_positive_container_reduction kn md); [|exact positive].
 eapply positivity_reduction_context.
 exact(nested_positivity_reduction_constructor_instance Δ t result instance actual steps valid).
Qed.
End Checked.

Lemma nested_case_head_metadata_arities (Σ:global_env_ext) kn md ci p
 (fresh:lookup_env Σ kn=None) :
 nested_case_head_metadata(arities_env Σ kn md).1 ci p=nested_case_head_metadata Σ.1 ci p.
Proof.
 unfold nested_case_head_metadata,lookup_inductive,lookup_inductive_gen,lookup_minductive_gen.
 change(lookup_env(arities_env Σ kn md).1 ci.(ci_ind).(inductive_mind)) with
  (if eqb ci.(ci_ind).(inductive_mind) kn then Some(InductiveDecl(arities_decl md)) else lookup_env Σ ci.(ci_ind).(inductive_mind)).
 destruct(eqb_spec ci.(ci_ind).(inductive_mind) kn) as [same|other]; [|reflexivity].
 rw same fresh. cbn[arities_decl ind_bodies]. rw nth_error_map.
 destruct(nth_error md.(ind_bodies) ci.(ci_ind).(inductive_ind)); reflexivity.
Qed.
Lemma nested_reduction_metadata_arities (Σ:global_env_ext) kn md t
 (fresh:lookup_env Σ kn=None) :
 nested_reduction_metadata(arities_env Σ kn md).1 t=nested_reduction_metadata Σ.1 t.
Proof.
 induction t using term_forall_list_ind; cbn in *; unfold test_def in *;
 try solve[solve_all; repeat progress(f_equal; solve_all)].
 - unfold nested_head_count.
   rw (nested_arities_constructor_signature Σ kn md fresh i n). repeat progress(f_equal; solve_all).
 - rw(nested_case_head_metadata_arities _ _ _ _ _ fresh).
 repeat progress(f_equal; solve_all).
Qed.
Lemma nested_typed_arities_reduction_metadata {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {Σ:global_env_ext} kn md Γ t T (wfAr:wf(arities_env Σ kn md))
 (fresh:lookup_env Σ kn=None)(typed:typing(arities_env Σ kn md) Γ t T) :
 nested_reduction_metadata Σ.1 t.
Proof.
 rw -(nested_reduction_metadata_arities Σ kn md t fresh).
 exact(nested_typed_reduction_metadata wfAr typed).
Qed.

Section AbstractMetadata.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ).
Fixpoint nested_abstraction_reduction_metadata owner marker u nrec parameters Γ source output
 (abstracted:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output){struct abstracted} :
 nested_reduction_metadata Σ.1 source -> nested_reduction_metadata Σ.1 output.
Proof.
 destruct abstracted as
 [parameters0 Γ0 source absent
 |parameters0 Γ0 args uniform absent
 |parameters0 Γ0 ind v args outputs other fields
 |parameters0 Γ0 na sa sb A B A' B' domain body
 |parameters0 Γ0 na sa sb A B b A' b' domain body
 |parameters0 Γ0 source next output reduces field
 |parameters0 Γ0 s s' A A' field
 |parameters0 Γ0 upT ups upf upf' field]; intro valid.
 - exact valid.
 - cbn in valid |- *. now apply forallb_skipn.
 - cbn in valid |- *. apply All_forallb. apply forallb_All in valid.
   revert args outputs fields valid. fix traverse 3.
   intros args outputs fields valid. destruct fields as [|a b args outputs field rest].
   + constructor.
   + destruct(nested_all_uncons valid) as [valid_a valid_args]. constructor.
     * exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ field valid_a).
     * exact(traverse _ _ rest valid_args).
 - cbn in valid |- *. apply andb_and in valid as [valid_A valid_B]. apply andb_and; split.
   + exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ domain valid_A).
   + exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ body valid_B).
 - cbn in valid |- *. apply andb_and in valid as [valid_A valid_b]. apply andb_and; split.
   + exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ domain valid_A).
   + exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ body valid_b).
 - apply(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ field).
   eapply nested_reduction_metadata_reduction; eassumption.
 - cbn in valid |- *. exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ field valid).
 - cbn in valid |- *. apply andb_and in valid as [pushable valid_f]. apply andb_and; split; [exact pushable|].
   exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ field valid_f).
Defined.
Lemma nested_constructor_instance_reduction_metadata u actual abstracted :
 nested_reduction_metadata Σ.1 abstracted -> forallb(nested_reduction_metadata Σ.1) actual ->
 nested_reduction_metadata Σ.1(nested_constructor_instance u actual abstracted).
Proof.
 intros source parameters. apply nested_reduction_metadata_subst.
 - now apply nested_reduction_metadata_instance.
 - now rw forallb_rev.
Qed.
End AbstractMetadata.

Lemma nested_reduction_metadata_let environment na sort b A B T :
 nested_reduction_metadata environment(tLetIn na sort b A B T) ->
 nested_reduction_metadata environment(subst0 [b] B).
Proof.
 cbn. intro valid. apply andb_and in valid as [definition body].
 apply andb_and in definition as [value typ]. apply nested_reduction_metadata_subst; [exact body|].
 cbn. now rw value.
Qed.
End PCUICNestedPositivityReductionMetadata.
Export PCUICNestedPositivityReductionMetadata.

(** * PCUICNestedPositivityBinderTyping *)

(** Binder-compatible normalization preserves typing and typed conversion of
    original sources. Structural transport handles context changes, universes
    and actual substitutions; computational metadata survives normalization.
    Symbolic output transport uses the structural results, not source typing. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICCumulativitySpec PCUICWfUniverses PCUICEquality.
Import PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound.
Import PCUICNestedPositivitySpec.

Module PCUICNestedPositivityBinderTyping.
Import ssreflect ssrbool.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Syntax.
Context {cf:checker_flags}(Σ:global_env_ext).
Lemma nested_binder_reduction_context Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall Δ, nested_binder_reduction Σ Δ t u.
Proof.
 induction reduced; intro Δ.
 - apply nbr_head. exact(positivity_reduction_context Σ Γ Δ _ _ p).
 - apply nbr_product; [apply IHreduced1|apply IHreduced2].
 - apply nbr_lambda; [apply IHreduced1|apply IHreduced2].
 - eapply nbr_trans; [apply IHreduced1|apply IHreduced2].
Qed.
Lemma nested_binder_reduction_instance Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall Δ instance, nested_binder_reduction Σ Δ(subst_instance instance t)(subst_instance instance u).
Proof.
 induction reduced; intros Δ instance.
 - apply nbr_head. eapply positivity_reduction_context. now apply nested_positivity_reduction_instance.
 - cbn. apply nbr_product; [apply IHreduced1|apply IHreduced2].
 - cbn. apply nbr_lambda; [apply IHreduced1|apply IHreduced2].
 - eapply nbr_trans; [apply IHreduced1|apply IHreduced2].
Qed.
End Syntax.
Section Typed.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ).
Lemma nested_head_reduction_comparison Γ t u (reduced:positivity_reduction Σ Γ t u) :
 forall T, typing Σ Γ t T -> convSpec0 typing Σ Γ  t u T.
Proof.
 induction reduced; intros T typed; [now apply conv_Refl|].
 destruct(positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ p _ typed) as [typed_next comparison].
 eapply conv_Trans; [exact(typing_closed_context typed)|exact comparison|now apply IHreduced].
Qed.
Theorem nested_binder_reduction_comparison Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 forall T, typing Σ Γ t T -> convSpec0 typing Σ Γ  t u T.
Proof.
 induction reduced; intros T typed.
 - eapply nested_head_reduction_comparison; eassumption.
 - pose proof(annotated_prod_decl typed) as domain.
   pose proof(inversion_Prod_codom typed) as body.
   pose proof(IHreduced1 _ (unlift_TypUniv domain)) as domain_conversion.
   pose proof(IHreduced2 _ body) as body_conversion.
   assert(comparison:convSpec0 typing Σ Γ (tProd na sa sb A B)(tProd na sa sb A' B')
      (tSort(Sort.sort_of_product sa sb))).
   { eapply conv_Prod; [reflexivity|apply eq_sort_refl| |apply eq_sort_refl| |exact domain|exact domain_conversion|exact body_conversion].
     - exact(typing_wf_sort wfΣ (unlift_TypUniv domain)).
     - exact(typing_wf_sort wfΣ body). }
   exact(conversion_retype wfΣ comparison typed).
 - destruct(ComputationalSoundness.annotated_lambda_parts typed) as [domain [codomain body]].
   pose proof(IHreduced1 _ (unlift_TypUniv domain)) as domain_conversion.
   pose proof(IHreduced2 _ body) as body_conversion.
   assert(comparison:convSpec0 typing Σ Γ (tLambda na sa sb A B b)(tLambda na sa sb A' B b')
      (tProd na sa sb A B)).
   { eapply conv_Lambda; [reflexivity|apply eq_sort_refl| |apply eq_sort_refl| |exact domain|exact domain_conversion| |exact body_conversion].
     - exact(typing_wf_sort wfΣ (unlift_TypUniv domain)).
     - exact(typing_wf_sort wfΣ codomain).
     - now apply conv_Refl. }
   exact(conversion_retype wfΣ comparison typed).
 - pose proof(IHreduced1 _ typed) as first.
   pose proof((conv_typing wfΣ _  _ _ _ first).2) as typed_next.
   eapply conv_Trans; [exact(typing_closed_context typed)|exact first|now apply IHreduced2].
Qed.
Corollary nested_binder_reduction_typing Γ t u T :
 nested_binder_reduction Σ Γ t u -> typing Σ Γ t T -> typing Σ Γ u T.
Proof.
 intros reduces typed. exact((conv_typing wfΣ _  _ _ _ (nested_binder_reduction_comparison _ _ _ reduces _ typed)).2).
Qed.
Lemma nested_binder_reduction_metadata Γ t u (reduced:nested_binder_reduction Σ Γ t u) :
 nested_reduction_metadata Σ.1 t -> nested_reduction_metadata Σ.1 u.
Proof.
 induction reduced; intro valid.
 - eapply nested_reduction_metadata_reduction; eassumption.
 - cbn in valid |- *. apply andb_and in valid as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - cbn in valid |- *. apply andb_and in valid as [domain body].
   apply andb_and; split; [now apply IHreduced1|now apply IHreduced2].
 - apply IHreduced2. now apply IHreduced1.
Qed.
End Typed.
End PCUICNestedPositivityBinderTyping.
Export PCUICNestedPositivityBinderTyping.

(** * PCUICNestedPositivityAnnotations *)

(** Nested positivity is invariant under reconstruction of annotation caches.
    Fresh markers remain symbolic. Closedness of instantiated fields is derived
    from checked original container declarations, not marker typing. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICNestedPositivity PCUICClosed PCUICCaseInstantiation PCUICUnivSubst.
Import PCUICClosedTyp PCUICWeakeningEnvTyp.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Import Lia.

Module PCUICNestedPositivityAnnotations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma nested_same_occurrences kn args args'
 (same : map annotation_skeleton args = map annotation_skeleton args') :
 All (fun occurrence_term => Box (no_ind_occ kn occurrence_term)) args -> All (fun occurrence_term => Box (no_ind_occ kn occurrence_term)) args'.
Proof.
 induction args as [|a args ih] in args', same |- *; destruct args'; cbn in same; try discriminate.
 - intros _. constructor.
 - injection same as head tail. intros [free rest]%nested_all_uncons.
   constructor; [now rw -(same_annotations_occurrence _ _ _ head)|now apply ih].
Qed.

Lemma nested_context_occurrence_skeleton kn Γ :
 test_context (no_ind_occ kn) (skeleton_context Γ) = test_context (no_ind_occ kn) Γ.
Proof.
 unfold skeleton_context, map_context.
 induction Γ as [|[na [b|] A s] Γ ih]; cbn; unfold test_decl, map_decl; cbn;
 rw ?annotation_skeleton_occurrence ?ih; reflexivity.
Qed.

Lemma nested_index_annotations kn u params actual actual' body
 (same : map annotation_skeleton actual = map annotation_skeleton actual') :
 nested_indices_nonrecursive kn u params actual body =
 nested_indices_nonrecursive kn u params actual' body.
Proof.
 unfold nested_indices_nonrecursive.
 rewrite <- (nested_context_occurrence_skeleton kn (subst_context (List.rev actual) 0 _)).
 rewrite <- (nested_context_occurrence_skeleton kn (subst_context (List.rev actual') 0 _)).
 now rw !skeleton_subst_context !map_rev same.
Qed.

Section NestedAnnotations.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} {wfΣ : wf Σ} (kn : kername) (md : mutual_inductive_body).

(** The recursive flags and the capture premise only see the skeleton. *)
Lemma nested_recursive_decl_annotations na sA A na' sA' A' (types : same_computational_annotations A A') :
 nested_recursive_decl Σ (vass na' sA' A') = nested_recursive_decl Σ (vass na sA A).
Proof. unfold nested_recursive_decl. cbn. f_equal. symmetry. now apply same_annotations_all_occ. Qed.
Lemma nested_rec_flags_vass_annotations Γ Γ' na sA A na' sA' A'
 (types : same_computational_annotations A A') (flags : nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ) :
 nested_rec_flags Σ (vass na' sA' A' :: Γ') = nested_rec_flags Σ (vass na sA A :: Γ).
Proof.
 cbn. rw flags. f_equal. apply nested_rec_flag_congr. unfold nested_decl_flag_equiv; cbn. split; [|split; [|exact I]].
 - symmetry. now apply same_annotations_all_occ.
 - intros k n. symmetry. now apply same_annotations_noccur.
Qed.
Lemma nested_capture_free_annotations Γ Γ' t t' (flags : nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ)
 (same : same_computational_annotations t t') : nested_capture_free Σ Γ t -> nested_capture_free Σ Γ' t'.
Proof.
 unfold nested_capture_free. rw flags. intro h.
 rw -(nested_capture_free_flags_congr _ _ _ _ (fun k n => same_annotations_noccur k n t t' same)). exact h.
Qed.

(** The target may have fewer lifts than the source: a dropped lift is read
    through, a kept one is read through on both sides by [npa_up]. *)
Fixpoint nested_positive_argument_annotation_transport heads Γ t
 (positive : nested_positive_argument Σ kn md heads Γ t) {struct positive} :
 forall Γ' t', lift_erasure t t' -> closedn #|Γ'| t' ->
 nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 nested_positive_argument Σ kn md heads Γ' t'
with nested_positive_container_annotation_transport heads Γ marker u t
 (positive : nested_positive_container Σ kn md heads Γ marker u t) {struct positive} :
 forall Γ' t', lift_erasure t t' -> closedn #|Γ'| t' ->
 nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 nested_positive_container Σ kn md heads Γ' marker u t'.
Proof.
 - intros Γ' t' same closed flags.
   destruct positive as
    [heads Γ t absent
    |heads Γ args ind body arity absent selected
    |heads Γ na sA sB A B absent positive
    |heads Γ na s b A B T positive
    |heads Γ t reduct red positive
    |heads Γ ind u args member absent
    |heads Γ ind u args container body nrec declared single independent index foreign
      npars bounded arity absent original_closed captures constructors
    |heads Γ s s' A positive
    |heads Γ upT ups upf positive].
   + apply npa_closed.
     exact (same_annotations_block_absence _ _ _ _ _ (lift_erasure_skeleton _ _ same) closed absent).
   + destruct (lift_erasure_ind_inv _ _ _ _ same) as [args' [-> erased]].
     eapply npa_recursive; [|eapply lift_erasure_arguments; [exact erased|exact closed|exact absent]|exact selected].
     now rw -(All2_length erased).
   + destruct (lift_erasure_prod_inv _ _ _ _ _ _ same) as [sA1 [sB1 [A1 [B1 [-> [types bodies]]]]]].
     cbn in closed. move/andP: closed=> [domain bodyclosed].
     apply npa_product.
     * exact (same_annotations_block_absence _ _ _ _ _ (lift_erasure_skeleton _ _ types) domain absent).
     * eapply nested_positive_argument_annotation_transport; try eassumption;
       try (apply nested_rec_flags_vass_annotations; [exact (lift_erasure_skeleton _ _ types)|exact flags]).
   + destruct (lift_erasure_letin_full_inv _ _ _ _ _ _ _ same) as [s1 [b1 [A1 [u1 [T1 [-> [values [_ bodies]]]]]]]].
     apply npa_let. eapply nested_positive_argument_annotation_transport; [exact positive| | |exact flags].
     * apply lift_erasure_subst; [now repeat constructor|exact bodies].
     * cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] bodyclosed] cache].
       apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
   + destruct (lift_erasure_reduction_simulation Σ Γ Γ' t reduct t' red same) as [u' [reduces aligned]].
     eapply npa_reduction; [exact reduces|].
     eapply nested_positive_argument_annotation_transport; [exact positive|exact aligned| |exact flags].
     exact (positivity_reduction_closed _ _ _ _ reduces _ closed).
   + destruct (lift_erasure_ind_inv _ _ _ _ same) as [args' [-> erased]].
     apply npa_head; [exact member|eapply lift_erasure_arguments; [exact erased|exact closed|exact absent]].
   + destruct (lift_erasure_ind_inv _ _ _ _ same) as [args' [-> erased]].
     assert (same_params : map annotation_skeleton (firstn container.(ind_npars) args) =
       map annotation_skeleton (firstn container.(ind_npars) args')).
     { apply All2_skeleton_map. eapply All2_impl; [now apply All2_firstn|].
       exact lift_erasure_skeleton. }
     assert (arguments : map annotation_skeleton args = map annotation_skeleton args').
     { apply All2_skeleton_map. eapply All2_impl; [exact erased|exact lift_erasure_skeleton]. }
     assert (lengths : #|args| = #|args'|) by exact (All2_length erased).
     eapply npa_nested with (container:=container) (body:=body) (nrec:=nrec).
     * exact declared.
     * exact single.
     * now rw -(nested_index_annotations kn u container.(ind_params) _ _ body same_params).
     * exact index.
     * exact foreign.
     * exact npars.
     * exact bounded.
     * now rw -lengths.
     * eapply lift_erasure_arguments with (args := skipn nrec args).
       -- now apply All2_skipn.
       -- now apply forallb_skipn.
       -- exact absent.
     * exact closed.
     * eapply nested_capture_free_annotations; [exact flags| |exact captures].
       exact (lift_erasure_skeleton _ _ same).
     * intros marker missing different zero fresh_heads fresh_arguments fresh_sources.
       assert (old_fresh : All (fun occurrence_term => Box (no_ind_occ marker.(inductive_mind) occurrence_term)) args).
       { eapply nested_same_occurrences; [symmetry; exact arguments|exact fresh_arguments]. }
       specialize (constructors marker missing different zero fresh_heads old_fresh fresh_sources).
       assert (count : #|firstn container.(ind_npars) args'| = #|smash_context [] container.(ind_params)|).
       { rw length_firstn smash_context_length -npars. apply Nat.min_l.
         rw -lengths arity (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ declared).
         rw npars. cbn. lia. }
       assert (same_prefix : map annotation_skeleton (firstn nrec args) =
         map annotation_skeleton (firstn nrec args')).
       { now rw -!firstn_map arguments. }
       assert (count' : #|nested_open_arguments container nrec args'| = #|smash_context [] container.(ind_params)|).
       { rw nested_open_arguments_length; [exact bounded| |].
         - move: count. rw length_firstn smash_context_length -npars. lia.
         - rw smash_context_length -npars. reflexivity. }
       clear count. rename count' into count.
       assert (sources : All (fun cd => closedn #|nested_open_arguments container nrec args'|
          (nested_constructor_source ind.(inductive_mind) container body cd)) body.(ind_ctors)).
       { rw count. destruct ind as [owner idx]. cbn in index. subst idx.
         pose proof (nested_declared_body_sources_typed (wfΣ := wfΣ) _ _ _ declared) as typed_sources.
         eapply All_impl; [exact typed_sources|]. intros cd [T typed].
         exact (subject_closed (Σ := (Σ.1,container.(ind_universes))) (wfΣ := wfΣ) typed). }
       revert constructors sources. generalize body.(ind_ctors). fix fields 2.
       intros cds constructors sources. destruct constructors as [|cd cds [abstracted [abstracts positive]] rest].
       -- constructor.
       -- destruct (nested_all_uncons sources) as [source_closed rest_closed].
          constructor; [exists abstracted; split; [exact abstracts|]|now apply fields].
          eapply nested_positive_container_annotation_transport; [exact positive| | |].
          ++ unfold nested_constructor_instance. apply lift_erasure_subst; [|apply lift_erasure_refl].
             apply All2_rev. apply nested_open_arguments_erasure. now apply All2_firstn.
          ++ eapply nested_constructor_instance_closed; [exact abstracts|exact source_closed|].
             rw length_app (nested_open_context_length u container nrec args' npars).
             apply nested_open_arguments_closed. exact closed.
          ++ rw !nested_rec_flags_app flags.
             now rw (nested_open_flags_annotations Σ (nested_rec_flags Σ Γ) u container nrec args' args (eq_sym same_prefix)).
   + destruct (lift_erasure_up_inv _ _ _ _ same) as [dropped|[r [r' [A1 [-> kept]]]]].
     * exact (nested_positive_argument_annotation_transport _ _ _ positive _ _ dropped closed flags).
     * apply npa_up. exact (nested_positive_argument_annotation_transport _ _ _ positive _ _ kept closed flags).
   + destruct (lift_erasure_upA_inv _ _ _ _ same) as [T1 [r' [g1 [-> [_ kept]]]]].
     cbn in closed. move/andP: closed => [_ closed]. apply npa_upA.
     exact (nested_positive_argument_annotation_transport _ _ _ positive _ _ kept closed flags).
 - intros Γ' t' same closed flags. destruct positive as
    [heads Γ marker u args absent
    |heads Γ marker u na sA sB A B argument body
    |heads Γ marker u na s b A B T positive
    |heads Γ marker u t reduct red positive].
   + destruct (lift_erasure_ind_inv _ _ _ _ same) as [args' [-> erased]].
     apply npc_conclusion. eapply lift_erasure_arguments; [exact erased|exact closed|exact absent].
   + destruct (lift_erasure_prod_inv _ _ _ _ _ _ same) as [sA1 [sB1 [A1 [B1 [-> [types bodies]]]]]].
     cbn in closed. move/andP: closed=> [domain bodyclosed].
     apply npc_product.
     * eapply nested_positive_argument_annotation_transport; try eassumption;
       try (apply nested_rec_flags_vass_annotations; [exact (lift_erasure_skeleton _ _ types)|exact flags]).
     * eapply nested_positive_container_annotation_transport; try eassumption;
       try (apply nested_rec_flags_vass_annotations; [exact (lift_erasure_skeleton _ _ types)|exact flags]).
   + destruct (lift_erasure_letin_full_inv _ _ _ _ _ _ _ same) as [s1 [b1 [A1 [u1 [T1 [-> [values [_ bodies]]]]]]]].
     apply npc_let.
     eapply nested_positive_container_annotation_transport; [exact positive| | |exact flags].
     * apply lift_erasure_subst; [now repeat constructor|exact bodies].
     * cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] bodyclosed] cache].
       apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
   + destruct (lift_erasure_reduction_simulation Σ Γ Γ' t reduct t' red same) as [u' [reduces aligned]].
     eapply npc_reduction; [exact reduces|].
     eapply nested_positive_container_annotation_transport; [exact positive|exact aligned| |exact flags].
     exact (positivity_reduction_closed _ _ _ _ reduces _ closed).
Defined.
Theorem nested_positive_constructor_annotation_transport i Γ t
 (positive : nested_positive_constructor Σ kn md i Γ t) :
 forall Γ' t', lift_erasure t t' -> closedn #|Γ'| t' ->
 nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 nested_positive_constructor Σ kn md i Γ' t'.
Proof.
 induction positive; intros Γ' t' same closed flags.
 - destruct (lift_erasure_ind_inv _ _ _ _ same) as [args' [-> erased]].
   apply npc_outer_conclusion. eapply lift_erasure_arguments; eassumption.
 - destruct (lift_erasure_prod_inv _ _ _ _ _ _ same) as [sA1 [sB1 [A1 [B1 [-> [types bodies]]]]]].
   cbn in closed. move/andP: closed=> [domain bodyclosed].
   apply npc_outer_product.
   + eapply nested_positive_argument_annotation_transport; try eassumption; reflexivity.
   + apply IHpositive; try assumption.
     apply nested_rec_flags_vass_annotations; [exact (lift_erasure_skeleton _ _ types)|exact flags].
 - destruct (lift_erasure_letin_full_inv _ _ _ _ _ _ _ same) as [s1 [b1 [A1 [u1 [T1 [-> [values [_ bodies]]]]]]]].
   apply npc_outer_let. apply IHpositive.
   + apply lift_erasure_subst; [now repeat constructor|exact bodies].
   + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] bodyclosed] cache].
     apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
   + exact flags.
Qed.
End NestedAnnotations.
End PCUICNestedPositivityAnnotations.
Export PCUICNestedPositivityAnnotations.

(** * PCUICNestedPositivityAbstractionAnnotations *)

Set Default Goal Selector "1".
(** Original-constructor abstraction is independent of annotation caches.
    Uniform formal parameters remain exact de Bruijn variables after reduction;
    no typing premise on a fresh symbolic marker is used. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICAnnotationSkeleton PCUICPositivityReduction.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Local Open Scope type_scope.

(** The skeleton forgets root lifts, so a term whose skeleton is a variable
    is that variable under lifts (TO_REVIEW.md, 56). *)
Lemma nested_skeleton_variable t n :
 annotation_skeleton t = tRel n -> up_of (tRel n) t.
Proof.
 induction t; cbn; try discriminate.
 - intros [= ->]. constructor.
 - intros same. constructor. eauto.
 - intros same. constructor. eauto.
Qed.

Lemma nested_up_of_skeleton p r : up_of p r -> annotation_skeleton r = annotation_skeleton p.
Proof. induction 1; cbn; congruence. Qed.

(** A lift erasure of a lifted variable is the variable under fewer lifts. *)
Lemma nested_lift_erasure_lambda_inv na sA sB A B b t' :
  lift_erasure (tLambda na sA sB A B b) t' ->
  ∑ sA' sB' A' B' b', (t' = tLambda na sA' sB' A' B' b') × (lift_erasure A A' × lift_erasure b b').
Proof.
  intros e; inversion e; subst.
  eexists _, _, _, _, _. split; [reflexivity|split; assumption].
Qed.

Lemma nested_up_of_erasure n r r' :
 up_of (tRel n) r -> lift_erasure r r' -> up_of (tRel n) r'.
Proof.
 intros up. induction up in r' |- *; intros e.
 - inversion e; subst. constructor.
 - apply lift_erasure_up_inv in e as [e|[x [x' [A' [-> e]]]]].
   + now apply IHup.
   + constructor. now apply IHup.
 - apply lift_erasure_upA_inv in e as [T1 [r1 [g1 [-> [_ e]]]]].
   constructor. now apply IHup.
Qed.

(** Reduction up to root lifts ([up_reduct], TO_REVIEW.md, 58) is simulated
    from a lift erasure of its source, in any context. *)
Lemma nested_up_reduct_erasure Σ Γ Γ' a r :
 up_reduct Σ Γ a r -> forall a', lift_erasure a a' ->
 ∑ r', up_reduct Σ Γ' a' r' * lift_erasure r r'.
Proof.
 induction 1 as [a b red|s s' a b _ ih|upT s' a b _ ih|a b c _ ih1 _ ih2]; intros a' e.
 - destruct (lift_erasure_reduction_simulation Σ Γ Γ' a b a' red e) as [b' [red' e']].
   exists b'. split; [now apply up_reduct_red|exact e'].
 - apply lift_erasure_up_inv in e as [e|[x [x' [A' [-> e]]]]].
   + now apply ih.
   + destruct (ih _ e) as [b' [red' e']]. exists b'. split; [now apply up_reduct_peel|exact e'].
 - apply lift_erasure_upA_inv in e as [T1 [r1 [g1 [-> [_ e]]]]].
   destruct (ih _ e) as [b' [red' e']]. exists b'. split; [now apply up_reduct_peelA|exact e'].
 - destruct (ih1 _ e) as [b' [red1 e1]]. destruct (ih2 _ e1) as [c' [red2 e2]].
   exists c'. split; [eapply up_reduct_trans; eassumption|exact e2].
Qed.

Lemma nested_uniform_variables_annotations Σ Γ Γ' variables args args' :
 All2 (fun a p => ∑ r, up_reduct Σ Γ a r * up_of p r) args (map tRel variables) ->
 All2 lift_erasure args args' ->
 All2 (fun a p => ∑ r, up_reduct Σ Γ' a r * up_of p r) args' (map tRel variables).
Proof.
 induction variables as [|n variables ih] in args, args' |- *;
 intros checked erased; destruct args as [|a args]; destruct args' as [|a' args'];
 try solve [inversion checked|inversion erased]; [constructor|].
 inversion checked as [|x y xs ys [r [first up]] rest]; subst.
 inversion erased as [|x y xs ys head tail]; subst.
 destruct (nested_up_reduct_erasure Σ Γ Γ' a r first a' head) as [result [reduced same]].
 constructor; [|eapply ih; eassumption].
 exists result. split; [exact reduced|]. exact (nested_up_of_erasure _ _ _ up same).
Qed.

Section AbstractionAnnotations.
Context {Σ : global_env_ext} (owner marker : inductive) (u : Instance.t) (nrec : nat).
Theorem nested_constructor_abstraction_annotations : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall variables, parameters = map tRel variables -> forall Γ' source',
 lift_erasure source source' ->
 ∑ output', abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ' source' output' *
   lift_erasure output output'.
Proof.
 fix transport 5. intros parameters Γ source output checked.
 destruct checked as
 [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind v args outputs foreign fields
 |parameters Γ na sa sb A B A' B' domain body
 |parameters Γ na sa sb A B b A' b' domain body
 |parameters Γ t next result reduced rest
 |parameters Γ s s' A A' rest |
 parameters Γ upT ups upf upf' rest];
 intros variables formal Γ' source' same.
 - exists source'. split; [apply anc_closed|exact same].
   rewrite <- (same_annotations_occurrence owner.(inductive_mind) _ _ (lift_erasure_skeleton _ _ same)).
   exact absent.
 - destruct (lift_erasure_ind_inv _ _ _ _ same) as [inputs [-> arguments]].
   exists (tInd marker u (skipn nrec inputs)). split.
   + apply anc_recursive.
     * rewrite formal in uniform. eapply nested_uniform_variables_annotations; [exact uniform|].
       now apply All2_firstn.
     * eapply nested_same_occurrences; [|eassumption].
       apply All2_skeleton_map. eapply All2_impl; [exact arguments|].
       intros ? ? e. exact (lift_erasure_skeleton _ _ e).
   + apply le_ind. now apply All2_skipn.
 - destruct (lift_erasure_ind_inv _ _ _ _ same) as [inputs [-> arguments]].
   assert (mapped : ∑ results,
     All2 (abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ') inputs results *
     All2 lift_erasure outputs results).
   { clear same. revert inputs arguments. revert args outputs fields. fix children 3.
     intros args outputs fields. destruct fields as [|a b args outputs first rest].
     - intros [|a' args'] equal; [exists []; split; constructor|inversion equal].
     - intros [|a' args'] equal; [inversion equal|].
       assert (head : lift_erasure a a') by (inversion equal; assumption).
       assert (tail : All2 lift_erasure args args') by (inversion equal; assumption).
       destruct (transport _ _ _ _ first variables formal Γ' a' head) as [b' [abstracted same_b]].
       destruct (children _ _ rest args' tail) as [results [abstracted_rest same_rest]].
       exists (b'::results). split; constructor; assumption. }
   destruct mapped as [results [abstracted aligned]].
   exists (tInd ind v results). split; [eapply anc_inductive; eassumption|].
   apply le_ind. exact aligned.
 - destruct (lift_erasure_prod_inv _ _ _ _ _ _ same)
     as [target_sa [target_sb [target_domain [target_body [-> [types bodies]]]]]].
   destruct (transport _ _ _ _ domain variables formal Γ' target_domain types)
     as [A1 [abstractA sameA]].
   assert (lifted : map (lift 1 0) parameters = map tRel (map S variables)).
   { rewrite formal. apply nested_lift_variables. }
   destruct (transport _ _ _ _ body (map S variables) lifted
     (vass na target_sa target_domain :: Γ') target_body bodies) as [B1 [abstractB sameB]].
   exists (tProd na target_sa target_sb A1 B1). split.
   + apply anc_product; [exact abstractA|now rewrite nested_lift_variables].
   + apply le_prod; assumption.
 - destruct (nested_lift_erasure_lambda_inv _ _ _ _ _ _ _ same)
     as [target_sa [target_sb [target_domain [target_type [target_body [-> [types bodies]]]]]]].
   destruct (transport _ _ _ _ domain variables formal Γ' target_domain types)
     as [A1 [abstractA sameA]].
   assert (lifted : map (lift 1 0) parameters = map tRel (map S variables)).
   { rewrite formal. apply nested_lift_variables. }
   destruct (transport _ _ _ _ body (map S variables) lifted
     (vass na target_sa target_domain :: Γ') target_body bodies) as [b1 [abstractB sameB]].
   exists (tLambda na target_sa target_sb A1 target_type b1). split.
   + apply anc_lambda; [exact abstractA|now rewrite nested_lift_variables].
   + apply le_lambda; assumption.
 - destruct (lift_erasure_reduction_simulation Σ Γ Γ' t next source' reduced same)
     as [next' [steps aligned]].
   destruct (transport _ _ _ _ rest variables formal Γ' next' aligned)
     as [result' [abstracted result_same]].
   exists result'. split; [eapply anc_reduction; eassumption|exact result_same].
 - apply lift_erasure_up_inv in same as [same|[r [r' [A0 [-> same]]]]].
   + destruct (transport _ _ _ _ rest variables formal Γ' source' same) as [out [abstracted annotations]].
     exists out. split; [exact abstracted|]. apply le_drop. exact annotations.
   + destruct (transport _ _ _ _ rest variables formal Γ' A0 same) as [out [abstracted annotations]].
     exists (tUp r r' out). split; [now apply anc_up|]. apply le_up. exact annotations.
 - apply lift_erasure_upA_inv in same as [T0 [r' [f0 [-> [shape same]]]]].
   destruct (transport _ _ _ _ rest variables formal Γ' f0 same) as [out [abstracted annotations]].
   exists (tUpA T0 r' out). split; [now apply anc_upA|]. apply le_upA; [exact shape|exact annotations].
Qed.
End AbstractionAnnotations.

(** * PCUICNestedPositivityAbstractionRenaming *)

Set Default Goal Selector "1".
(** Original uniform parameters and constructor abstraction are preserved by
    swapping two undeclared names, modulo annotation caches. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICAnnotationSkeleton PCUICPositivityReduction.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Local Open Scope type_scope.

Section FreshAbstraction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (left right : kername)
 (left_missing : lookup_env Σ left = None) (right_missing : lookup_env Σ right = None).
Let f := nested_swap_name left right.
Lemma nested_fresh_swap_up_reduct Γ Γ' a r :
 up_reduct Σ Γ a r ->
 ∑ r', up_reduct Σ Γ' (nested_map_names f a) r' * lift_erasure (nested_map_names f r) r'.
Proof.
 induction 1 as [a b red|s s' a b _ ih|upT s' a b _ ih|a b c _ ih1 _ ih2].
 - destruct (nested_fresh_swap_reduction wfΣ left right left_missing right_missing Γ a b red)
     as [b' [reduces e]].
   exists b'. split; [apply up_reduct_red; eapply positivity_reduction_context; exact reduces|exact e].
 - destruct ih as [b' [red e]]. exists b'. split; [cbn; now apply up_reduct_peel|exact e].
 - destruct ih as [b' [red e]]. exists b'. split; [cbn; now apply up_reduct_peelA|exact e].
 - destruct ih1 as [b1 [red1 e1]]. destruct ih2 as [c1 [red2 e2]].
   destruct (nested_up_reduct_erasure Σ Γ' Γ' _ _ red2 b1 e1) as [c2 [red3 e3]].
   exists c2. split; [eapply up_reduct_trans; eassumption|eapply lift_erasure_trans; eassumption].
Qed.

Lemma nested_fresh_swap_uniform Γ Γ' variables args :
 All2 (fun a p => ∑ r, up_reduct Σ Γ a r * up_of p r) args (map tRel variables) ->
 All2 (fun a p => ∑ r, up_reduct Σ Γ' a r * up_of p r) (map (nested_map_names f) args) (map tRel variables).
Proof.
 induction variables as [|n variables ih] in args |- *; intros checked;
 destruct args as [|a args]; try solve [inversion checked]; [constructor|].
 inversion checked as [|x y xs ys [r [head up]] tail]; subst. cbn.
 destruct (nested_fresh_swap_up_reduct Γ Γ' a r head) as [result [reduces same]].
 constructor; [|now apply ih].
 exists result. split; [exact reduces|].
 eapply nested_up_of_erasure; [|exact same].
 clear -up. induction up; cbn; constructor; assumption.
Qed.

Variables owner marker : inductive.
Variable u : Instance.t.
Variable nrec : nat.
Hypothesis owner_fixed : f owner.(inductive_mind) = owner.(inductive_mind).
Lemma nested_swap_owner_absence t :
 no_ind_occ owner.(inductive_mind) (nested_map_names f t) = no_ind_occ owner.(inductive_mind) t.
Proof.
 pose proof (nested_map_names_occurrence f (nested_swap_name_injective left right) owner.(inductive_mind) t) as same.
 now rewrite owner_fixed in same.
Qed.
Lemma nested_swap_owner_inductive : nested_map_inductive f owner = owner.
Proof. destruct owner; unfold nested_map_inductive; cbn in *; now rewrite owner_fixed. Qed.

Theorem nested_fresh_swap_abstraction : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall variables, parameters = map tRel variables -> forall Γ',
 ∑ output', abstract_nested_constructor Σ owner (nested_map_inductive f marker) u nrec
   (map tRel variables) Γ' (nested_map_names f source) output' *
   lift_erasure (nested_map_names f output) output'.
Proof.
 fix transport 5. intros parameters Γ source output checked.
 destruct checked as
 [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind v args outputs foreign fields
 |parameters Γ na sa sb A B A' B' domain body
 |parameters Γ na sa sb A B b A' b' domain body
 |parameters Γ t next result reduced rest
 |parameters Γ s s' A A' inner |
 parameters Γ upT ups upf upf' inner]; intros variables formal Γ'.
 - exists (nested_map_names f t). split; [apply anc_closed; now rewrite nested_swap_owner_absence|apply lift_erasure_refl].
 - cbn. rewrite nested_swap_owner_inductive.
   exists (tInd (nested_map_inductive f marker) u (skipn nrec (map (nested_map_names f) args))). split.
   + apply anc_recursive.
     * rewrite firstn_map. rewrite formal in uniform. eapply nested_fresh_swap_uniform; exact uniform.
     * apply All_map. eapply All_impl; [exact absent|]. intros t present. now rewrite nested_swap_owner_absence.
   + cbn. rewrite skipn_map. apply lift_erasure_refl.
 - assert (mapped : ∑ results,
     All2 (abstract_nested_constructor Σ owner (nested_map_inductive f marker) u nrec (map tRel variables) Γ')
       (map (nested_map_names f) args) results *
     All2 lift_erasure (map (nested_map_names f) outputs) results).
   { revert args outputs fields. fix children 3.
     intros args outputs fields. destruct fields as [|a b args outputs first rest].
     - exists []; split; constructor.
     - destruct (transport _ _ _ _ first variables formal Γ') as [b' [abstracted same_b]].
       destruct (children _ _ rest) as [results [abstracted_rest same_rest]].
       exists (b'::results). split; constructor; assumption. }
   destruct mapped as [results [abstracted aligned]].
   exists (tInd (nested_map_inductive f ind) v results). split.
   + eapply anc_inductive; [|exact abstracted]. cbn. intro equal. apply foreign.
     apply (nested_swap_name_injective left right).
     change (f ind.(inductive_mind) = f owner.(inductive_mind)). now rewrite owner_fixed.
   + cbn. apply le_ind. exact aligned.
 - destruct (transport _ _ _ _ domain variables formal Γ') as [A1 [abstractA sameA]].
   assert (lifted : map (lift 1 0) parameters = map tRel (map S variables)).
   { rewrite formal. apply nested_lift_variables. }
   destruct (transport _ _ _ _ body (map S variables) lifted
     (vass na sa (nested_map_names f A) :: Γ')) as [B1 [abstractB sameB]].
   exists (tProd na sa sb A1 B1). split.
   + apply anc_product; [exact abstractA|now rewrite nested_lift_variables].
   + cbn. apply le_prod; assumption.
 - destruct (transport _ _ _ _ domain variables formal Γ') as [A1 [abstractA sameA]].
   assert (lifted : map (lift 1 0) parameters = map tRel (map S variables)).
   { rewrite formal. apply nested_lift_variables. }
   destruct (transport _ _ _ _ body (map S variables) lifted
     (vass na sa (nested_map_names f A) :: Γ')) as [b1 [abstractB sameB]].
   exists (tLambda na sa sb A1 (nested_map_names f B) b1). split.
   + apply anc_lambda; [exact abstractA|now rewrite nested_lift_variables].
   + cbn. apply le_lambda; assumption.
 - destruct (nested_fresh_swap_reduction wfΣ left right left_missing right_missing Γ t next reduced)
     as [next' [steps aligned]].
   destruct (transport _ _ _ _ rest variables formal Γ') as [result' [abstracted result_same]].
   destruct (nested_constructor_abstraction_annotations owner (nested_map_inductive f marker) u nrec
     _ _ _ _ abstracted variables eq_refl Γ' next' aligned) as [final [abstract_final final_same]].
   exists final. split.
   + eapply anc_reduction; [eapply positivity_reduction_context; exact steps|exact abstract_final].
   + eapply lift_erasure_trans; eassumption.
 - destruct (transport _ _ _ _ inner variables formal Γ') as [A1 [abstractA sameA]].
   exists (tUp s s' A1). split.
   + cbn. apply anc_up. exact abstractA.
   + cbn. apply le_up. exact sameA.
 - destruct (transport _ _ _ _ inner variables formal Γ') as [A1 [abstractA sameA]].
   exists (tUpA (nested_map_names f upT) ups A1). split.
   + cbn. apply anc_upA. exact abstractA.
   + cbn. apply le_upA; [apply arity_shape_refl|exact sameA].
Qed.
End FreshAbstraction.

(** * PCUICNestedPositivityMarkerConditions *)

Set Default Goal Selector "1".
(** Nesting guards and instantiated fields respect permutations of undeclared
    names. Parameter and index metadata are justified by checked declarations. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICInduction PCUICGuardSpecification PCUICAnnotationSkeleton PCUICPositivityReduction.
Import PCUICNestedPositivitySpec.
Local Open Scope type_scope.
Lemma nested_map_context_occurrence f (injective : forall x y, f x=f y -> x=y) kn (Γ:context) :
 test_context (no_ind_occ (f kn)) (map_context (nested_map_names f) Γ) =
 test_context (no_ind_occ kn) Γ.
Proof.
 unfold map_context. induction Γ as [|[na [b|] A s] Γ ih]; cbn;
 unfold test_decl, map_decl in *; cbn in *; rewrite ?ih, ?(nested_map_names_occurrence f injective); reflexivity.
Qed.
Lemma nested_swap_absence_inverse left right kn t :
 no_ind_occ kn (nested_map_names (nested_swap_name left right) t) =
 no_ind_occ (nested_swap_name left right kn) t.
Proof.
 pose proof (nested_map_names_occurrence _ (nested_swap_name_injective left right)
   (nested_swap_name left right kn) t) as same.
 now rewrite nested_swap_name_involutive in same.
Qed.
Lemma nested_swap_absence_fresh left right kn t :
 no_ind_occ left t -> no_ind_occ right t -> no_ind_occ kn t ->
 no_ind_occ (nested_swap_name left right kn) t.
Proof.
 intros hl hr hk. rewrite <- nested_swap_absence_inverse.
 rewrite (same_annotations_occurrence kn _ _ (nested_swap_fresh_skeleton left right t hl hr)). exact hk.
Qed.
Lemma nested_swap_head_involutive left right ind :
 nested_map_inductive (nested_swap_name left right)
   (nested_map_inductive (nested_swap_name left right) ind) = ind.
Proof. destruct ind; unfold nested_map_inductive; cbn. now rewrite nested_swap_name_involutive. Qed.

Section CheckedConditions.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (left right : kername)
 (left_missing : lookup_env Σ left = None) (right_missing : lookup_env Σ right = None).
Let f := nested_swap_name left right.
Lemma nested_swap_missing name : lookup_env Σ name = None -> lookup_env Σ (f name) = None.
Proof.
 intro missing. unfold f, nested_swap_name.
 destruct (eqb_spec name left); [exact right_missing|].
 destruct (eqb_spec name right); [exact left_missing|exact missing].
Qed.
Lemma nested_swap_index_guard kn ind md body u actual :
 f kn = kn -> declared_inductive Σ ind md body ->
 nested_indices_nonrecursive kn u md.(ind_params) (map (nested_map_names f) actual) body =
 nested_indices_nonrecursive kn u md.(ind_params) actual body.
Proof.
 intros fixed declared. unfold nested_indices_nonrecursive.
 pose proof (nested_map_context_occurrence f (nested_swap_name_injective left right) kn
   (subst_context (List.rev actual) 0
     (subst_instance u (expand_lets_ctx md.(ind_params) body.(ind_indices))))) as equivariant.
 rewrite fixed in equivariant. rewrite <- equivariant.
 rewrite nested_map_names_subst_context, map_rev.
 rewrite <- (nested_context_occurrence_skeleton kn (subst_context _ _ _)).
 rewrite <- (nested_context_occurrence_skeleton kn (subst_context _ _ _)).
 rewrite !skeleton_subst_context.
 pose proof (nested_fresh_swap_index_context wfΣ left right ind md body u left_missing right_missing declared) as contexts.
 change (skeleton_context (map_context (nested_map_names f)
   (subst_instance u (expand_lets_ctx md.(ind_params) body.(ind_indices)))) =
   skeleton_context (subst_instance u (expand_lets_ctx md.(ind_params) body.(ind_indices)))) in contexts.
 now rewrite contexts.
Qed.
End CheckedConditions.

Lemma nested_skeleton_instance_retract u t :
 annotation_skeleton (subst_instance u t) =
 annotation_skeleton (subst_instance u (annotation_skeleton t)).
Proof.
 induction t using term_forall_list_ind; cbn in *;
 unfold map_def_su, map_def, map_predicate, map_branch, erased_context, map_context, map_decl_su, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat progress (cbn in *; autorewrite with map; f_equal; solve_all).
Qed.
Lemma nested_same_annotations_instance u t t' :
 same_computational_annotations t t' ->
 same_computational_annotations (subst_instance u t) (subst_instance u t').
Proof.
 unfold same_computational_annotations. intro same.
 rewrite (nested_skeleton_instance_retract u t), (nested_skeleton_instance_retract u t').
 now rewrite same.
Qed.

Lemma nested_map_instance_annotations f u actual source target :
 same_computational_annotations (nested_map_names f source) target ->
 same_computational_annotations
   (nested_map_names f (nested_constructor_instance u actual source))
   (nested_constructor_instance u (map (nested_map_names f) actual) target).
Proof.
 intro same. unfold nested_constructor_instance.
 rewrite nested_map_names_subst, map_rev, nested_map_names_instance.
 apply same_annotations_subst; [reflexivity|now apply nested_same_annotations_instance].
Qed.

Lemma erased_context_subst_instance u Γ :
 erased_context (subst_instance u Γ) = erased_context Γ.
Proof. induction Γ as [|d Γ ih]; [reflexivity|]. cbn. unfold erased_context in *. cbn. f_equal. exact ih. Qed.

Lemma lift_erasure_subst_instance u t t' :
 lift_erasure t t' -> lift_erasure (subst_instance u t) (subst_instance u t').
Proof.
 intros e. induction e using lift_erasure_rect'; cbn.
 all: try solve [constructor; auto].
 all: try solve [apply le_upA; [eapply arity_shape_trans; [apply arity_shape_instance|]; eapply arity_shape_trans; [eassumption|]; apply arity_shape_sym, arity_shape_instance|auto]].
 - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
 - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
 - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
 - constructor; cbn; auto; try now rewrite H.
   all: apply All2_map; eapply All2_impl; [eassumption|]; cbn;
     first [intros b b' [hctx hb]; split; [exact hctx|auto] | auto].
 - constructor. apply All2_map. eapply All2_impl; [exact X0|].
   intros d d' [n' [ty [body ra]]]. cbn. repeat split; auto.
 - constructor. apply All2_map. eapply All2_impl; [exact X0|].
   intros d d' [n' [ty [body ra]]]. cbn. repeat split; auto.
 - apply le_prim.
   pose proof (nested_skeleton_instance_retract u (tPrim p)) as e1.
   pose proof (nested_skeleton_instance_retract u (tPrim p')) as e2.
   cbn in e1, e2, H |- *. congruence.
Qed.

Lemma nested_map_instance_erasure f u actual actual' source target :
 All2 lift_erasure (map (nested_map_names f) actual) actual' ->
 lift_erasure (nested_map_names f source) target ->
 lift_erasure
   (nested_map_names f (nested_constructor_instance u actual source))
   (nested_constructor_instance u actual' target).
Proof.
 intros args same. unfold nested_constructor_instance.
 rewrite nested_map_names_subst, map_rev, nested_map_names_instance.
 apply lift_erasure_subst; [|now apply lift_erasure_subst_instance].
 apply All2_rev. exact args.
Qed.

(** * PCUICNestedPositivityMarkerTransport *)

(** Positivity is equivariant under swapping two undeclared inductive names.
    The proof includes nested containers and their universally fresh constructor
    witnesses. It uses closedness, never typing of a symbolic marker head. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICCaseInstantiation PCUICGuardSpecification PCUICAnnotationSkeleton PCUICPositivityReduction.
Import PCUICClosedTyp PCUICWeakeningEnvTyp.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Import Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section CheckedSwap.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (left right : kername)
 (left_missing : lookup_env Σ left = None) (right_missing : lookup_env Σ right = None)
 (kn : kername) (md : mutual_inductive_body).
Let f := nested_swap_name left right.
Let map_head (h:nesting_head) : nesting_head := (nested_map_inductive f h.1,h.2).
Hypothesis fixed : f kn = kn.
(** Swapping two undeclared names keeps declaredness, hence the recursive
    flags of a renamed binder. *)
Lemma nested_swap_declared name : nested_declared Σ (f name) = nested_declared Σ name.
Proof.
 unfold f, nested_swap_name, nested_declared.
 destruct (eqb_spec name left) as [e|ne].
 - subst name. rewrite left_missing, right_missing. reflexivity.
 - destruct (eqb_spec name right) as [e|ne'].
   + subst name. rewrite left_missing, right_missing. reflexivity.
   + reflexivity.
Qed.
Lemma nested_swap_recursive_decl na sA A :
 nested_recursive_decl Σ (vass na sA (nested_map_names f A)) = nested_recursive_decl Σ (vass na sA A).
Proof.
 unfold nested_recursive_decl. cbn. rewrite nested_map_names_all_occ. f_equal.
 apply all_ind_occ_ext. intro name. apply nested_swap_declared.
Qed.
Lemma nested_rec_flags_vass_swap Γ Γ' na sA A (flags : nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ) :
 nested_rec_flags Σ (vass na sA (nested_map_names f A) :: Γ') = nested_rec_flags Σ (vass na sA A :: Γ).
Proof.
 cbn. rewrite flags. f_equal. apply nested_rec_flag_congr. unfold nested_decl_flag_equiv; cbn. split; [|split; [|exact I]].
 - rewrite nested_map_names_all_occ. apply all_ind_occ_ext. intro name. apply nested_swap_declared.
 - intros k n. apply nested_map_names_noccur.
Qed.
Lemma nested_swap_twice name : f (f name) = name.
Proof. apply nested_swap_name_involutive. Qed.
Lemma nested_swap_head_twice ind : nested_map_inductive f (nested_map_inductive f ind) = ind.
Proof. apply nested_swap_head_involutive. Qed.
Lemma nested_swap_arg_absence name t : no_ind_occ name (nested_map_names f t) = no_ind_occ (f name) t.
Proof. apply nested_swap_absence_inverse. Qed.
Lemma nested_swap_block_occurrence Γ Γ' t : #|Γ'| = #|Γ| ->
 no_block_occ kn Γ' (nested_map_names f t) = no_block_occ kn Γ t.
Proof.
 intro lengths. unfold no_block_occ. rewrite nested_map_names_closed, lengths.
 pose proof (nested_map_names_occurrence f (nested_swap_name_injective left right) kn t) as equal.
 now rewrite fixed in equal; rewrite equal.
Qed.
Lemma nested_swap_block_arguments Γ Γ' args : #|Γ'| = #|Γ| ->
 All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args -> All (fun occurrence_term => Box (no_block_occ kn Γ' occurrence_term)) (map (nested_map_names f) args).
Proof.
 intros lengths checked. apply All_map. eapply All_impl; [exact checked|].
 intros t present. now rewrite (nested_swap_block_occurrence Γ Γ' t lengths).
Qed.
Lemma nested_swap_current_head ind : ind.(inductive_mind) = kn -> nested_map_inductive f ind = ind.
Proof. destruct ind as [name idx]; cbn. intro same; subst name. unfold nested_map_inductive; cbn. now rewrite fixed. Qed.
Lemma nested_swap_declared_head ind container body :
 declared_inductive Σ ind container body -> nested_map_inductive f ind = ind.
Proof.
 intro declared. eapply (nested_fresh_swap_declared_head left right left_missing right_missing).
 apply declared_inductive_lookup_gen. now apply (declared_inductive_to_gen (wfΣ:=wfΣ)).
Qed.
Lemma nested_swap_source_fixed ind container body cd T :
 typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
   (nested_constructor_source ind.(inductive_mind) container body cd) T ->
 same_computational_annotations
   (nested_map_names f (nested_constructor_source ind.(inductive_mind) container body cd))
   (nested_constructor_source ind.(inductive_mind) container body cd).
Proof.
 intro typed. apply nested_swap_fresh_skeleton;
 eapply (typing_undeclared_inductive_absent (Σ := (Σ.1,container.(ind_universes)))); [exact wfΣ|exact left_missing|exact typed|exact wfΣ|exact right_missing|exact typed].
Qed.

Lemma nested_swap_source_erasure ind container body cd T :
 typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
   (nested_constructor_source ind.(inductive_mind) container body cd) T ->
 lift_erasure
   (nested_map_names f (nested_constructor_source ind.(inductive_mind) container body cd))
   (nested_constructor_source ind.(inductive_mind) container body cd).
Proof.
 intro typed. apply nested_swap_fresh_erasure;
 eapply (typing_undeclared_inductive_absent (Σ := (Σ.1,container.(ind_universes)))); [exact wfΣ|exact left_missing|exact typed|exact wfΣ|exact right_missing|exact typed].
Qed.

Lemma nested_swap_capture_free Γ Γ' t (flags : nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ) :
 nested_capture_free Σ Γ t -> nested_capture_free Σ Γ' (nested_map_names f t).
Proof.
 unfold nested_capture_free. rewrite flags. intro h.
 rewrite <- (nested_capture_free_flags_congr _ _ _ _ (fun k n => eq_sym (nested_map_names_noccur f t k n))). exact h.
Qed.
Fixpoint nested_positive_argument_swap heads Γ t
 (positive : nested_positive_argument Σ kn md heads Γ t) {struct positive} :
 closedn #|Γ| t -> forall Γ', #|Γ'| = #|Γ| -> nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 nested_positive_argument Σ kn md (map map_head heads) Γ' (nested_map_names f t)
with nested_positive_container_swap heads Γ marker u t
 (positive : nested_positive_container Σ kn md heads Γ marker u t) {struct positive} :
 closedn #|Γ| t -> forall Γ', #|Γ'| = #|Γ| -> nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 nested_positive_container Σ kn md (map map_head heads) Γ'
   (nested_map_inductive f marker) u (nested_map_names f t).
Proof.
 - intros closed Γ' lengths flags. destruct positive as
    [heads Γ t absent
    |heads Γ args ind body arity absent selected
    |heads Γ na sa sb A B absent positive
    |heads Γ na s b A B T positive
    |heads Γ t reduct red positive
    |heads Γ ind u args member absent
    |heads Γ ind u args container body nrec declared single independent index foreign
      npars bounded arity absent original_closed captures constructors
    |heads Γ s s' A positive
    |heads Γ upT ups upf positive].
   + apply npa_closed. now rewrite (nested_swap_block_occurrence Γ Γ' _ lengths).
   + cbn. rewrite nested_swap_current_head by exact (proj1 selected).
     eapply npa_recursive; [now rewrite length_map|eapply nested_swap_block_arguments; eassumption|exact selected].
   + cbn in closed |- *. apply andb_true_iff in closed as [domain bodyclosed].
     apply npa_product.
     * now rewrite (nested_swap_block_occurrence Γ Γ' _ lengths).
     * eapply nested_positive_argument_swap; [exact positive|exact bodyclosed|cbn; now rewrite lengths|].
       now apply nested_rec_flags_vass_swap.
   + cbn. apply npa_let. pose proof (nested_map_names_subst f B [b] 0) as substituted. cbn [map] in substituted. rewrite <- substituted. eapply nested_positive_argument_swap; [exact positive| |exact lengths|exact flags].
     cbn in closed. apply andb_true_iff in closed as [closed cache].
     apply andb_true_iff in closed as [closed bodyclosed].
     apply andb_true_iff in closed as [value typeclosed].
     apply closedn_subst0; [cbn; now rewrite value|cbn; now rewrite Nat.add_1_r].
   + destruct (nested_fresh_swap_reduction wfΣ left right left_missing right_missing Γ t reduct red)
       as [next [reduces same]].
     eapply npa_reduction; [eapply positivity_reduction_context; exact reduces|].
     eapply nested_positive_argument_annotation_transport.
     * eapply nested_positive_argument_swap; [exact positive| |exact lengths|exact flags].
       eapply positivity_reduction_closed; eassumption.
     * exact same.
     * eapply positivity_reduction_closed; [exact reduces|].
       rewrite nested_map_names_closed. now rewrite lengths.
     * reflexivity.
   + cbn. apply npa_head.
     * change (In (map_head (ind,u)) (map map_head heads)). now apply in_map.
     * eapply nested_swap_block_arguments; eassumption.
   + cbn. rewrite (nested_swap_declared_head ind container body declared).
     eapply npa_nested with (container:=container) (body:=body) (nrec:=nrec).
     * exact declared.
     * exact single.
     * rewrite firstn_map. rewrite (nested_swap_index_guard wfΣ left right left_missing right_missing kn ind container body u _ fixed declared). exact independent.
     * exact index.
     * exact foreign.
     * exact npars.
     * exact bounded.
     * now rewrite length_map.
     * rewrite skipn_map. eapply nested_swap_block_arguments; eassumption.
     * cbn. rewrite forallb_map. eapply forallb_impl; [|exact original_closed].
       intros term present. now rewrite nested_map_names_closed, lengths.
     * unfold nested_capture_free.
       rewrite (nested_capture_free_flags_congr _ _ _ (nested_map_names f (tInd ind u args)));
         [exact (nested_swap_capture_free _ _ (tInd ind u args) flags captures)|intros; reflexivity].
     * intros marker missing different zero fresh_heads fresh_args fresh_sources.
       set (oldmarker := nested_map_inductive f marker).
       assert (old_missing : lookup_env Σ oldmarker.(inductive_mind) = None).
       { apply (nested_swap_missing left right left_missing right_missing). exact missing. }
       assert (old_different : oldmarker.(inductive_mind) <> kn).
       { intro equal. apply different. change (f marker.(inductive_mind) = kn) in equal.
         apply (f_equal f) in equal. change (f (f marker.(inductive_mind)) = f kn) in equal.
         rewrite nested_swap_twice, fixed in equal. exact equal. }
       assert (old_heads : All (fun h => Box (oldmarker.(inductive_mind) <> h.1.(inductive_mind))) heads).
       { apply All_map_inv in fresh_heads. eapply All_impl; [exact fresh_heads|].
         intros [h hu] [excludes]. constructor. intro equal. apply excludes. cbn in equal |- *.
         apply (f_equal f) in equal. change (f (f marker.(inductive_mind)) = f h.(inductive_mind)) in equal.
         now rewrite nested_swap_twice in equal. }
       assert (old_args : All (fun occurrence_term => Box (no_ind_occ oldmarker.(inductive_mind) occurrence_term)) args).
       { apply All_map_inv in fresh_args. eapply All_impl; [exact fresh_args|].
         intros term present. cbn beta in present. now rewrite nested_swap_arg_absence in present. }
       assert (typed_sources : All (fun cd => ∑ T,
         typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
           (nested_constructor_source ind.(inductive_mind) container body cd) T) body.(ind_ctors)).
       { destruct ind as [name idx]. cbn in index. subst idx.
         exact (nested_declared_body_sources_typed (wfΣ:=wfΣ) _ _ _ declared). }
       assert (old_sources : All (fun cd => Box (no_ind_occ oldmarker.(inductive_mind)
          (nested_constructor_source ind.(inductive_mind) container body cd))) body.(ind_ctors)).
       { pose proof (All_mix typed_sources fresh_sources) as together.
         eapply All_impl; [exact together|]. intros cd [[T typed] [present]]. constructor.
         apply nested_swap_absence_fresh; [| |exact present];
         eapply (typing_undeclared_inductive_absent (Σ := (Σ.1,container.(ind_universes)))); [exact wfΣ|exact left_missing|exact typed|exact wfΣ|exact right_missing|exact typed]. }
       specialize (constructors oldmarker old_missing old_different zero old_heads old_args old_sources).
       assert (container_fixed : f ind.(inductive_mind) = ind.(inductive_mind)).
       { pose proof (nested_swap_declared_head ind container body declared) as equal.
         exact (f_equal inductive_mind equal). }
       set (variables := firstn nrec (List.rev (List.seq 0 container.(ind_npars)))).
       assert (formals : firstn nrec (to_extended_list (smash_context [] container.(ind_params))) = map tRel variables).
       { apply nested_constructor_formal_parameters. symmetry; exact npars. }
       assert (count : #|firstn container.(ind_npars) args| = #|smash_context [] container.(ind_params)|).
       { rewrite length_firstn, smash_context_length, <- npars. apply Nat.min_l.
         rewrite arity, (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared), <- npars. cbn. lia. }
       revert constructors typed_sources. generalize body.(ind_ctors). fix fields 2.
       intros cds constructors typed_sources. destruct constructors as [|cd cds [abstracted [abstracts positive]] rest].
       -- constructor.
       -- destruct (nested_all_uncons typed_sources) as [[T typed] rest_typed].
          destruct (nested_fresh_swap_abstraction wfΣ left right left_missing right_missing
            ind oldmarker (abstract_ind_instance container) nrec container_fixed
            _ _ _ _ abstracts variables formals (smash_context [] container.(ind_params)))
            as [renamed [abstract_renamed same_renamed]].
          change (abstract_nested_constructor Σ ind (nested_map_inductive f (nested_map_inductive f marker))
            (abstract_ind_instance container) nrec (map tRel variables) (smash_context [] container.(ind_params))
            (nested_map_names f (nested_constructor_source ind.(inductive_mind) container body cd)) renamed) in abstract_renamed.
          rewrite nested_swap_head_twice in abstract_renamed.
          destruct (nested_constructor_abstraction_annotations ind marker (abstract_ind_instance container) nrec
            _ _ _ _ abstract_renamed variables eq_refl (smash_context [] container.(ind_params))
            (nested_constructor_source ind.(inductive_mind) container body cd)
            (nested_swap_source_erasure ind container body cd T typed))
            as [final [abstract_final same_final]].
          constructor; [exists final; split; [now rewrite formals|]|now apply fields].
          assert (open_count : #|nested_open_arguments container nrec args| = #|smash_context [] container.(ind_params)|).
          { rewrite nested_open_arguments_length; [|exact bounded|].
            - rewrite smash_context_length, <- npars. reflexivity.
            - revert count. rewrite length_firstn, smash_context_length, <- npars. lia. }
          assert (source_closed : closedn #|nested_open_arguments container nrec args|
            (nested_constructor_source ind.(inductive_mind) container body cd)).
          { rewrite open_count. exact (subject_closed (Σ := (Σ.1,container.(ind_universes))) (wfΣ:=wfΣ) typed). }
          assert (instance_closed : closedn #|Γ ,,, nested_open_context u container nrec args|
            (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted)).
          { eapply nested_constructor_instance_closed; [exact abstracts|exact source_closed|].
            rewrite app_context_length, (nested_open_context_length u container nrec args npars).
            apply nested_open_arguments_closed. exact original_closed. }
          assert (open_lengths : #|Γ' ,,, nested_open_context u container nrec (map (nested_map_names f) args)| =
            #|Γ ,,, nested_open_context u container nrec args|).
          { rewrite !app_context_length, (nested_open_context_length u container nrec args npars)
, (nested_open_context_length u container nrec (map _ args) npars), lengths. reflexivity. }
          assert (open_flags : nested_rec_flags Σ (Γ' ,,, nested_open_context u container nrec (map (nested_map_names f) args)) =
            nested_rec_flags Σ (Γ ,,, nested_open_context u container nrec args)).
          { rewrite !nested_rec_flags_app, flags. unfold nested_open_context.
            rewrite firstn_map, <- map_rev. apply nested_rec_flags_subst_context_names.
            intro term. rewrite nested_map_names_all_occ. apply all_ind_occ_ext; intro name. apply nested_swap_declared. }
          pose proof (nested_positive_container_swap _ _ _ _ _ positive instance_closed _ open_lengths open_flags) as swapped.
          change (nested_positive_container Σ kn md
            ((nested_map_inductive f (nested_map_inductive f marker),u)::map map_head heads)
            (Γ' ,,, nested_open_context u container nrec (map (nested_map_names f) args))
            (nested_map_inductive f (nested_map_inductive f marker)) u
            (nested_map_names f (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted))) in swapped.
          rewrite nested_swap_head_twice in swapped.
          rewrite nested_open_arguments_map_names.
          eapply nested_positive_container_annotation_transport; [exact swapped| | |reflexivity].
          ++ apply nested_map_instance_erasure.
             ** apply All2_refl. intros; apply lift_erasure_refl.
             ** exact (lift_erasure_trans _ _ _ same_renamed same_final).
          ++ eapply nested_constructor_instance_closed; [exact abstract_final| |].
             ** rewrite length_map. exact source_closed.
             ** rewrite forallb_map, app_context_length, (nested_open_context_length u container nrec (map _ args) npars).
                eapply forallb_impl; [|exact (nested_open_arguments_closed container nrec args _ original_closed)].
                intros term _ present. now rewrite nested_map_names_closed, lengths.
   + cbn in closed |- *. apply npa_up.
     eapply nested_positive_argument_swap; [exact positive|exact closed|exact lengths|exact flags].
   + cbn in closed |- *. apply andb_and in closed as [_ closed]. apply npa_upA.
     eapply nested_positive_argument_swap; [exact positive|exact closed|exact lengths|exact flags].
 - intros closed Γ' lengths flags. destruct positive as
    [heads Γ marker u args absent
    |heads Γ marker u na sa sb A B argument body
    |heads Γ marker u na s b A B T positive
    |heads Γ marker u t reduct red positive].
   + cbn. apply npc_conclusion. eapply nested_swap_block_arguments; eassumption.
   + cbn in closed |- *. apply andb_true_iff in closed as [domain bodyclosed]. apply npc_product.
     * eapply nested_positive_argument_swap; [exact argument|exact domain|exact lengths|exact flags].
     * eapply nested_positive_container_swap; [exact body|exact bodyclosed|cbn; now rewrite lengths|].
       now apply nested_rec_flags_vass_swap.
   + cbn. apply npc_let. pose proof (nested_map_names_subst f B [b] 0) as substituted. cbn [map] in substituted. rewrite <- substituted. eapply nested_positive_container_swap; [exact positive| |exact lengths|exact flags].
     cbn in closed. apply andb_true_iff in closed as [closed cache].
     apply andb_true_iff in closed as [closed bodyclosed].
     apply andb_true_iff in closed as [value typeclosed].
     apply closedn_subst0; [cbn; now rewrite value|cbn; now rewrite Nat.add_1_r].
   + destruct (nested_fresh_swap_reduction wfΣ left right left_missing right_missing Γ t reduct red)
       as [next [reduces same]].
     eapply npc_reduction; [eapply positivity_reduction_context; exact reduces|].
     eapply nested_positive_container_annotation_transport.
     * eapply nested_positive_container_swap; [exact positive| |exact lengths|exact flags].
       eapply positivity_reduction_closed; eassumption.
     * exact same.
     * eapply positivity_reduction_closed; [exact reduces|].
       rewrite nested_map_names_closed. now rewrite lengths.
     * reflexivity.
Defined.
Theorem nested_positive_constructor_swap i Γ t
 (positive : nested_positive_constructor Σ kn md i Γ t) :
 closedn #|Γ| t -> forall Γ', #|Γ'| = #|Γ| -> nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 nested_positive_constructor Σ kn md i Γ' (nested_map_names f t).
Proof.
 induction positive; intros closed Γ' lengths flags.
 - cbn. rewrite nested_swap_current_head by reflexivity. apply npc_outer_conclusion.
   eapply nested_swap_block_arguments; eassumption.
 - cbn in closed |- *. apply andb_true_iff in closed as [domain bodyclosed]. apply npc_outer_product.
   + eapply (nested_positive_argument_swap []); eassumption.
   + apply IHpositive; [exact bodyclosed|cbn; now rewrite lengths|].
     now apply nested_rec_flags_vass_swap.
 - cbn. apply npc_outer_let.
   pose proof (nested_map_names_subst f B [b] 0) as substituted.
   cbn [map] in substituted. rewrite <- substituted. apply IHpositive; [|exact lengths|exact flags].
   cbn in closed. apply andb_true_iff in closed as [closed cache].
   apply andb_true_iff in closed as [closed bodyclosed].
   apply andb_true_iff in closed as [value typeclosed].
   apply closedn_subst0; [cbn; now rewrite value|cbn; now rewrite Nat.add_1_r].
Qed.
End CheckedSwap.

(** * PCUICNestedPositivityComparisonInvariants *)

(** Closedness, constructor shape and saturation for the shared typed
    abstraction specification. These structural proofs do not inspect the
    comparison evidence carried by uniform parameters. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICNestedPositivity PCUICClosed PCUICLiftSubst PCUICCaseInstantiation.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Import Lia.

Module PCUICNestedPositivityComparisonInvariants.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Invariants.
Context(cmp:global_env_ext->context->term->term->term->Type).
Theorem nested_comparison_abstraction_closed Σ owner marker u nrec :
 forall parameters Γ source result,
 comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source result ->
 forall k, closedn k source -> closedn k result.
Proof.
 fix preserve 5. intros parameters Γ source result abstracted k ready.
 destruct abstracted as
   [parameters Γ t absent
   |parameters Γ args nonproof uniform absent
   |parameters Γ ind v args args' nonproof different children
   |parameters Γ na sa sb A B A' B' nonproof domain codomain
   |parameters Γ na sa sb A B b A' b' nonproof domain body
   |parameters Γ t reduct result nonproof reduces rest
   |parameters Γ s s' A A' nonproof inner
   |parameters Γ upT ups upf upf' nonproof inner]; cbn [closedn] in *.
 - exact ready.
 - now apply forallb_skipn.
 - clear nonproof. revert args args' children ready. fix fields 3.
   intros args args' children ready. destruct children as [|a a' args args' one rest].
   + reflexivity.
   + move/andP: ready => [head tail]. apply/andP. split.
     * exact (preserve _ _ _ _ one k head).
     * exact (fields _ _ rest tail).
 - move/andP: ready => [domain_closed codomain_closed]. apply/andP. split.
   + exact (preserve _ _ _ _ domain k domain_closed).
   + exact (preserve _ _ _ _ codomain (S k) codomain_closed).
 - move/andP: ready => [/andP [domain_closed cache_closed] body_closed].
   apply/andP. split; [apply/andP; split|].
   + exact (preserve _ _ _ _ domain k domain_closed).
   + exact cache_closed.
   + exact (preserve _ _ _ _ body (S k) body_closed).
 - apply (preserve _ _ _ _ rest k).
   exact (positivity_reduction_closed Σ Γ t reduct reduces k ready).
 - exact (preserve _ _ _ _ inner k ready).
 - move/andP: ready => [arity_closed body_closed]. apply/andP. split; [exact arity_closed|]. exact (preserve _ _ _ _ inner k body_closed).
Qed.

Theorem nested_comparison_constructor_instance_closed Σ owner marker v nrec parameters Γ source abstracted
 u actual k :
 comparison_abstract_nested_constructor cmp Σ owner marker v nrec parameters Γ source abstracted ->
 closedn #|actual| source -> forallb (closedn k) actual ->
 closedn k (nested_constructor_instance u actual abstracted).
Proof.
 intros abstracts source_closed actual_closed. unfold nested_constructor_instance.
 apply closedn_subst0.
 - now rw forallb_rev.
 - rw closedn_subst_instance List.length_rev.
   eapply closed_upwards.
   + exact (nested_comparison_abstraction_closed _ _ _ _ _ _ _ _ _ abstracts _ source_closed).
   + lia.
Qed.

Lemma nested_comparison_abstraction_telescope Σ owner marker u nrec parameters Γ source abstracted :
 comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source abstracted ->
 nested_constructor_telescope owner source -> nested_constructor_telescope marker abstracted.
Proof.
 intros checked. induction checked; intro shape.
 - pose proof (nested_constructor_telescope_occurrence _ _ shape) as occurs. congruence.
 - constructor.
 - inversion shape; subst. contradiction.
 - inversion shape; subst. constructor. now apply IHchecked2.
 - inversion shape.
 - apply IHchecked. eapply nested_constructor_telescope_reduction; eassumption.
 - inversion shape.
 - inversion shape.
Qed.
Section Saturation.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (signature:nested_head_signature) (models:nested_signature_models Σ signature)
 (owner marker:inductive) (u:Instance.t) (nrec arity:nat)
 (original:signature owner None=Some arity) (fresh:signature marker None=None).
Let target := nested_signature_add signature marker (arity-nrec).
Lemma nested_comparison_head_saturated parameters Γ source result :
 comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source result ->
 nested_head_saturated signature source -> nested_head_saturated target result.
Proof.
 revert parameters Γ source result. fix transport 5. intros parameters Γ source result abstraction saturated.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args nonproof uniform absent
 |parameters Γ ind inst args args' nonproof different children
 |parameters Γ na sA sB A A' B B' nonproof domain body
 |parameters Γ na sA sB A A' B b b' nonproof domain body
 |parameters Γ t t' result nonproof reduces rest
 |parameters Γ s s' A A' nonproof inner |
 parameters Γ upT ups upf upf' nonproof inner].
 - eapply nested_head_saturated_extension; [apply nested_signature_add_extends; exact fresh|exact saturated].
 - cbn in saturated |- *. apply andb_and in saturated as [count arguments]. apply andb_and; split.
   + unfold nested_head_count,target. rw nested_signature_added. unfold nested_head_count in count. rw original in count.
     apply Nat.eqb_eq in count. now rw length_skipn count Nat.eqb_refl.
   + apply forallb_skipn. apply All_forallb. eapply All_impl; [now apply forallb_All|].
     intros t valid. eapply nested_head_saturated_extension; [apply nested_signature_add_extends;exact fresh|exact valid].
 - cbn in saturated |- *. apply andb_and in saturated as [head arguments]. apply andb_and; split.
   + rw -(All2_length children). eapply nested_head_count_extension; [apply nested_signature_add_extends; exact fresh|exact head].
   + apply forallb_All in arguments. clear head nonproof. revert args args' children arguments. fix fields 3.
     intros args args' children arguments. destruct children as [|a b args args' child children]; cbn; [reflexivity|].
     destruct (nested_all_uncons arguments) as [valid remaining]. apply andb_and; split.
     * eapply transport; eassumption.
     * eapply fields; eassumption.
 - cbn in saturated |- *. apply andb_and in saturated as [domain_valid body_valid]. apply andb_and; split; eapply transport; eassumption.
 - cbn in saturated |- *. apply andb_and in saturated as [domain_valid body_valid]. apply andb_and; split; eapply transport; eassumption.
 - eapply transport; [exact rest|]. eapply nested_head_saturated_reduction; [exact wfΣ|exact models|exact reduces|exact saturated].
 - cbn in saturated |- *. eapply transport; eassumption.
 - cbn in saturated |- *. eapply transport; eassumption.
Qed.
Lemma nested_comparison_instance_saturated parameters Γ source result inst actual :
 comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source result ->
 nested_head_saturated signature source -> forallb (nested_head_saturated signature) actual ->
 nested_head_saturated target (nested_constructor_instance inst actual result).
Proof.
 intros abstraction source_valid arguments. unfold nested_constructor_instance.
 apply nested_head_saturated_subst.
 - rw nested_head_saturated_instance. eapply nested_comparison_head_saturated; eassumption.
 - rw forallb_rev. apply All_forallb. eapply All_impl; [now apply forallb_All|].
   intros t valid. eapply nested_head_saturated_extension; [apply nested_signature_add_extends;exact fresh|exact valid].
Qed.
End Saturation.
End Invariants.

Section ComparisonMetadata.
Context (cmp:global_env_ext -> context -> term -> term -> term -> Type)
 {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}{Σ:global_env_ext}(wfΣ:wf Σ).
Fixpoint nested_comparison_abstraction_reduction_metadata owner marker u nrec parameters Γ source output
 (abstracted:comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source output){struct abstracted} :
 nested_reduction_metadata Σ.1 source -> nested_reduction_metadata Σ.1 output.
Proof.
 destruct abstracted as
 [parameters0 Γ0 source absent
 |parameters0 Γ0 args nonproof uniform absent
 |parameters0 Γ0 ind v args outputs nonproof other fields
 |parameters0 Γ0 na sa sb A B A' B' nonproof domain body
 |parameters0 Γ0 na sa sb A B b A' b' nonproof domain body
 |parameters0 Γ0 source next output nonproof reduces field
 |parameters0 Γ0 s s' A A' nonproof inner
 |parameters0 Γ0 upT ups upf upf' nonproof inner]; intro valid.
 - exact valid.
 - cbn in valid |- *. now apply forallb_skipn.
 - cbn in valid |- *. apply All_forallb. apply forallb_All in valid.
   clear nonproof. revert args outputs fields valid. fix traverse 3.
   intros args outputs fields valid. destruct fields as [|a b args outputs field rest].
   + constructor.
   + destruct(nested_all_uncons valid) as [valid_a valid_args]. constructor.
     * exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ field valid_a).
     * exact(traverse _ _ rest valid_args).
 - cbn in valid |- *. apply andb_and in valid as [valid_A valid_B]. apply andb_and; split.
   + exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ domain valid_A).
   + exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ body valid_B).
 - cbn in valid |- *. apply andb_and in valid as [valid_A valid_b]. apply andb_and; split.
   + exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ domain valid_A).
   + exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ body valid_b).
 - apply(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ field).
   eapply nested_reduction_metadata_reduction; eassumption.
 - cbn in valid |- *.
   exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ inner valid).
 - cbn in valid |- *. apply andb_and in valid as [pushable valid_f]. apply andb_and; split; [exact pushable|].
   exact(nested_comparison_abstraction_reduction_metadata _ _ _ _ _ _ _ _ inner valid_f).
Defined.
End ComparisonMetadata.
End PCUICNestedPositivityComparisonInvariants.
Export PCUICNestedPositivityComparisonInvariants.

(** * PCUICNestedPositivityComparisonAnnotations *)

(** Nested positivity is invariant under reconstruction of annotation caches.
    Fresh markers remain symbolic. Closedness of instantiated fields is derived
    from checked original container declarations, not marker typing. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICNestedPositivity PCUICClosed PCUICCaseInstantiation PCUICUnivSubst.
Import PCUICClosedTyp PCUICWeakeningEnvTyp.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Import Lia.

Module PCUICNestedPositivityComparisonAnnotations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section NestedAnnotations.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} {wfΣ : wf Σ} (cmp:global_env_ext->context->term->term->term->Type)
 (kn : kername) (md : mutual_inductive_body).

(** The recursive flags and the capture premise only see the skeleton. *)
Lemma comparison_recursive_decl_annotations na sA A na' sA' A' (types : same_computational_annotations A A') :
 nested_recursive_decl Σ (vass na' sA' A') = nested_recursive_decl Σ (vass na sA A).
Proof. unfold nested_recursive_decl. cbn. f_equal. symmetry. now apply same_annotations_all_occ. Qed.
Lemma comparison_rec_flags_vass_annotations Γ Γ' na sA A na' sA' A'
 (types : same_computational_annotations A A') (flags : nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ) :
 nested_rec_flags Σ (vass na' sA' A' :: Γ') = nested_rec_flags Σ (vass na sA A :: Γ).
Proof.
 cbn. rw flags. f_equal. apply nested_rec_flag_congr. unfold nested_decl_flag_equiv; cbn. split; [|split; [|exact I]].
 - symmetry. now apply same_annotations_all_occ.
 - intros k n. symmetry. now apply same_annotations_noccur.
Qed.
Lemma comparison_capture_free_annotations Γ Γ' t t' (flags : nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ)
 (same : same_computational_annotations t t') : nested_capture_free Σ Γ t -> nested_capture_free Σ Γ' t'.
Proof.
 unfold nested_capture_free. rw flags. intro h.
 rw -(nested_capture_free_flags_congr _ _ _ _ (fun k n => same_annotations_noccur k n t t' same)). exact h.
Qed.

(** The target may have fewer lifts than the source: a dropped lift is read
    through, a kept one is read through on both sides by [cpa_up]. *)
Fixpoint comparison_positive_argument_annotation_transport heads Γ t
 (positive : comparison_positive_argument cmp Σ kn md heads Γ t) {struct positive} :
 forall Γ' t', lift_erasure t t' -> closedn #|Γ'| t' ->
 nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 comparison_positive_argument cmp Σ kn md heads Γ' t'
with comparison_positive_container_annotation_transport heads Γ marker u t
 (positive : comparison_positive_container cmp Σ kn md heads Γ marker u t) {struct positive} :
 forall Γ' t', lift_erasure t t' -> closedn #|Γ'| t' ->
 nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 comparison_positive_container cmp Σ kn md heads Γ' marker u t'.
Proof.
 - intros Γ' t' same closed flags.
   destruct positive as
    [heads Γ t absent
    |heads Γ args ind body arity absent selected
    |heads Γ na sA sB A B absent positive
    |heads Γ na s b A B T positive
    |heads Γ t reduct red positive
    |heads Γ ind u args member absent
    |heads Γ ind u args container body nrec declared single independent index foreign
      npars bounded arity absent original_closed captures constructors
    |heads Γ s s' A positive
    |heads Γ upT ups upf positive].
   + apply cpa_closed.
     exact (same_annotations_block_absence _ _ _ _ _ (lift_erasure_skeleton _ _ same) closed absent).
   + destruct (lift_erasure_ind_inv _ _ _ _ same) as [args' [-> erased]].
     eapply cpa_recursive; [|eapply lift_erasure_arguments; [exact erased|exact closed|exact absent]|exact selected].
     now rw -(All2_length erased).
   + destruct (lift_erasure_prod_inv _ _ _ _ _ _ same) as [sA1 [sB1 [A1 [B1 [-> [types bodies]]]]]].
     cbn in closed. move/andP: closed=> [domain bodyclosed].
     apply cpa_product.
     * exact (same_annotations_block_absence _ _ _ _ _ (lift_erasure_skeleton _ _ types) domain absent).
     * eapply comparison_positive_argument_annotation_transport; try eassumption;
       try (apply comparison_rec_flags_vass_annotations; [exact (lift_erasure_skeleton _ _ types)|exact flags]).
   + destruct (lift_erasure_letin_full_inv _ _ _ _ _ _ _ same) as [s1 [b1 [A1 [u1 [T1 [-> [values [_ bodies]]]]]]]].
     apply cpa_let. eapply comparison_positive_argument_annotation_transport; [exact positive| | |exact flags].
     * apply lift_erasure_subst; [now repeat constructor|exact bodies].
     * cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] bodyclosed] cache].
       apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
   + destruct (lift_erasure_reduction_simulation Σ Γ Γ' t reduct t' red same) as [u' [reduces aligned]].
     eapply cpa_reduction; [exact reduces|].
     eapply comparison_positive_argument_annotation_transport; [exact positive|exact aligned| |exact flags].
     exact (positivity_reduction_closed _ _ _ _ reduces _ closed).
   + destruct (lift_erasure_ind_inv _ _ _ _ same) as [args' [-> erased]].
     apply cpa_head; [exact member|eapply lift_erasure_arguments; [exact erased|exact closed|exact absent]].
   + destruct (lift_erasure_ind_inv _ _ _ _ same) as [args' [-> erased]].
     assert (same_params : map annotation_skeleton (firstn container.(ind_npars) args) =
       map annotation_skeleton (firstn container.(ind_npars) args')).
     { apply All2_skeleton_map. eapply All2_impl; [now apply All2_firstn|].
       exact lift_erasure_skeleton. }
     assert (arguments : map annotation_skeleton args = map annotation_skeleton args').
     { apply All2_skeleton_map. eapply All2_impl; [exact erased|exact lift_erasure_skeleton]. }
     assert (lengths : #|args| = #|args'|) by exact (All2_length erased).
     eapply cpa_nested with (container:=container) (body:=body) (nrec:=nrec).
     * exact declared.
     * exact single.
     * now rw -(nested_index_annotations kn u container.(ind_params) _ _ body same_params).
     * exact index.
     * exact foreign.
     * exact npars.
     * exact bounded.
     * now rw -lengths.
     * eapply lift_erasure_arguments with (args := skipn nrec args).
       -- now apply All2_skipn.
       -- now apply forallb_skipn.
       -- exact absent.
     * exact closed.
     * eapply comparison_capture_free_annotations; [exact flags| |exact captures].
       exact (lift_erasure_skeleton _ _ same).
     * intros marker missing different zero fresh_heads fresh_arguments fresh_sources.
       assert (old_fresh : All (fun occurrence_term => Box (no_ind_occ marker.(inductive_mind) occurrence_term)) args).
       { eapply nested_same_occurrences; [symmetry; exact arguments|exact fresh_arguments]. }
       specialize (constructors marker missing different zero fresh_heads old_fresh fresh_sources).
       assert (count : #|firstn container.(ind_npars) args'| = #|smash_context [] container.(ind_params)|).
       { rw length_firstn smash_context_length -npars. apply Nat.min_l.
         rw -lengths arity (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ declared).
         rw npars. cbn. lia. }
       assert (same_prefix : map annotation_skeleton (firstn nrec args) =
         map annotation_skeleton (firstn nrec args')).
       { now rw -!firstn_map arguments. }
       assert (count' : #|nested_open_arguments container nrec args'| = #|smash_context [] container.(ind_params)|).
       { rw nested_open_arguments_length; [exact bounded| |].
         - move: count. rw length_firstn smash_context_length -npars. lia.
         - rw smash_context_length -npars. reflexivity. }
       clear count. rename count' into count.
       assert (sources : All (fun cd => closedn #|nested_open_arguments container nrec args'|
          (nested_constructor_source ind.(inductive_mind) container body cd)) body.(ind_ctors)).
       { rw count. destruct ind as [owner idx]. cbn in index. subst idx.
         pose proof (nested_declared_body_sources_typed (wfΣ := wfΣ) _ _ _ declared) as typed_sources.
         eapply All_impl; [exact typed_sources|]. intros cd [T typed].
         exact (subject_closed (Σ := (Σ.1,container.(ind_universes))) (wfΣ := wfΣ) typed). }
       revert constructors sources. generalize body.(ind_ctors). fix fields 2.
       intros cds constructors sources. destruct constructors as [|cd cds [abstracted [abstracts positive]] rest].
       -- constructor.
       -- destruct (nested_all_uncons sources) as [source_closed rest_closed].
          constructor; [exists abstracted; split; [exact abstracts|]|now apply fields].
          eapply comparison_positive_container_annotation_transport; [exact positive| | |].
          ++ unfold nested_constructor_instance. apply lift_erasure_subst; [|apply lift_erasure_refl].
             apply All2_rev. apply nested_open_arguments_erasure. now apply All2_firstn.
          ++ eapply nested_comparison_constructor_instance_closed; [exact abstracts|exact source_closed|].
             rw length_app (nested_open_context_length u container nrec args' npars).
             apply nested_open_arguments_closed. exact closed.
          ++ rw !nested_rec_flags_app flags.
             now rw (nested_open_flags_annotations Σ (nested_rec_flags Σ Γ) u container nrec args' args (eq_sym same_prefix)).
   + destruct (lift_erasure_up_inv _ _ _ _ same) as [dropped|[r [r' [A1 [-> kept]]]]].
     * exact (comparison_positive_argument_annotation_transport _ _ _ positive _ _ dropped closed flags).
     * apply cpa_up. exact (comparison_positive_argument_annotation_transport _ _ _ positive _ _ kept closed flags).
   + destruct (lift_erasure_upA_inv _ _ _ _ same) as [T1 [r' [g1 [-> [_ kept]]]]].
     cbn in closed. move/andP: closed => [_ closed]. apply cpa_upA.
     exact (comparison_positive_argument_annotation_transport _ _ _ positive _ _ kept closed flags).
 - intros Γ' t' same closed flags. destruct positive as
    [heads Γ marker u args absent
    |heads Γ marker u na sA sB A B argument body
    |heads Γ marker u na s b A B T positive
    |heads Γ marker u t reduct red positive].
   + destruct (lift_erasure_ind_inv _ _ _ _ same) as [args' [-> erased]].
     apply cpc_conclusion. eapply lift_erasure_arguments; [exact erased|exact closed|exact absent].
   + destruct (lift_erasure_prod_inv _ _ _ _ _ _ same) as [sA1 [sB1 [A1 [B1 [-> [types bodies]]]]]].
     cbn in closed. move/andP: closed=> [domain bodyclosed].
     apply cpc_product.
     * eapply comparison_positive_argument_annotation_transport; try eassumption;
       try (apply comparison_rec_flags_vass_annotations; [exact (lift_erasure_skeleton _ _ types)|exact flags]).
     * eapply comparison_positive_container_annotation_transport; try eassumption;
       try (apply comparison_rec_flags_vass_annotations; [exact (lift_erasure_skeleton _ _ types)|exact flags]).
   + destruct (lift_erasure_letin_full_inv _ _ _ _ _ _ _ same) as [s1 [b1 [A1 [u1 [T1 [-> [values [_ bodies]]]]]]]].
     apply cpc_let.
     eapply comparison_positive_container_annotation_transport; [exact positive| | |exact flags].
     * apply lift_erasure_subst; [now repeat constructor|exact bodies].
     * cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] bodyclosed] cache].
       apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
   + destruct (lift_erasure_reduction_simulation Σ Γ Γ' t reduct t' red same) as [u' [reduces aligned]].
     eapply cpc_reduction; [exact reduces|].
     eapply comparison_positive_container_annotation_transport; [exact positive|exact aligned| |exact flags].
     exact (positivity_reduction_closed _ _ _ _ reduces _ closed).
Defined.
Theorem comparison_positive_constructor_annotation_transport i Γ t
 (positive : comparison_positive_constructor cmp Σ kn md i Γ t) :
 forall Γ' t', lift_erasure t t' -> closedn #|Γ'| t' ->
 nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 comparison_positive_constructor cmp Σ kn md i Γ' t'.
Proof.
 induction positive; intros Γ' t' same closed flags.
 - destruct (lift_erasure_ind_inv _ _ _ _ same) as [args' [-> erased]].
   apply cpc_outer_conclusion. eapply lift_erasure_arguments; eassumption.
 - destruct (lift_erasure_prod_inv _ _ _ _ _ _ same) as [sA1 [sB1 [A1 [B1 [-> [types bodies]]]]]].
   cbn in closed. move/andP: closed=> [domain bodyclosed].
   apply cpc_outer_product.
   + eapply comparison_positive_argument_annotation_transport; try eassumption; reflexivity.
   + apply IHpositive; try assumption.
     apply comparison_rec_flags_vass_annotations; [exact (lift_erasure_skeleton _ _ types)|exact flags].
 - destruct (lift_erasure_letin_full_inv _ _ _ _ _ _ _ same) as [s1 [b1 [A1 [u1 [T1 [-> [values [_ bodies]]]]]]]].
   apply cpc_outer_let. apply IHpositive.
   + apply lift_erasure_subst; [now repeat constructor|exact bodies].
   + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] bodyclosed] cache].
     apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
   + exact flags.
Qed.
End NestedAnnotations.
End PCUICNestedPositivityComparisonAnnotations.
Export PCUICNestedPositivityComparisonAnnotations.

(** * PCUICNestedPositivityComparisonAbstractionMarkers *)

(** Change fresh output markers while retaining the original source, context,
    and comparison evidence. Only the output skeleton is permuted. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotationSkeleton.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.

Module PCUICNestedPositivityComparisonAbstractionMarkers.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Markers.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (left right:kername)
 (left_missing:lookup_env Σ left=None)(right_missing:lookup_env Σ right=None)
 (cmp:global_env_ext->context->term->term->term->Type).
Let f:=nested_swap_name left right.
Lemma comparison_fresh_arguments_skeleton args:
 forallb(no_ind_occ left)args -> forallb(no_ind_occ right)args ->
 map annotation_skeleton(map(nested_map_names f)args)=map annotation_skeleton args.
Proof.
 induction args as [|a args ih]; cbn; [reflexivity|].
 move=> /andP[al ar] /andP[bl br]. rw (ih ar br).
 f_equal. exact(nested_swap_fresh_skeleton left right a al bl).
Qed.
Lemma comparison_fresh_arguments_erasure args:
 forallb(no_ind_occ left)args -> forallb(no_ind_occ right)args ->
 All2 lift_erasure (map(nested_map_names f)args) args.
Proof.
 induction args as [|a args ih]; cbn; [constructor|].
 move=> /andP[al ar] /andP[bl br]. constructor; [|exact (ih ar br)].
 exact(nested_swap_fresh_erasure left right a al bl).
Qed.
Theorem comparison_abstraction_swap owner marker u nrec:
 forall parameters Γ source output,
 comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source output ->
 no_ind_occ left source -> no_ind_occ right source ->
 ∑ output', comparison_abstract_nested_constructor cmp Σ owner (nested_map_inductive f marker)
   u nrec parameters Γ source output' *
   lift_erasure(nested_map_names f output)output'.
Proof.
 fix transport 5. intros parameters Γ source output checked al bl.
 destruct checked as [parameters Γ t absent|
  parameters Γ args nonproof uniform absent|
  parameters Γ ind v args outputs nonproof foreign children|
  parameters Γ na sa sb A B A' B' nonproof domain body|
  parameters Γ na sa sb A B b A' b' nonproof domain body|
  parameters Γ t next output nonproof reduced rest|
  parameters Γ s s' A A' nonproof rest |
  parameters Γ upT ups upf upf' nonproof rest].
 - exists t. split; [now apply canc_closed|exact(nested_swap_fresh_erasure left right t al bl)].
 - cbn in al,bl. move/andP:al=>[head_left args_left]. move/andP:bl=>[head_right args_right].
   exists(tInd(nested_map_inductive f marker)u(skipn nrec args)). split.
   + apply canc_recursive; assumption.
   + cbn. constructor.
     apply comparison_fresh_arguments_erasure; now apply forallb_skipn.
 - cbn in al,bl. move/andP:al=>[head_left args_left]. move/andP:bl=>[head_right args_right].
   assert(head_fixed:nested_map_inductive f ind=ind).
   { destruct ind as [name index]. unfold nested_map_inductive; cbn in *. f_equal.
     apply nested_swap_name_fixed; intro equal; subst name;
       first [rw eqb_refl in head_left; discriminate | rw eqb_refl in head_right; discriminate]. }
   assert(mapped:∑ results,All2(comparison_abstract_nested_constructor cmp Σ owner (nested_map_inductive f marker)
      u nrec parameters Γ)args results *
      All2 lift_erasure (map(nested_map_names f)outputs) results).
   { clear nonproof. revert args outputs children args_left args_right. fix fields 3.
     intros args outputs children. destruct children as [|a b args outputs one rest]; cbn.
     - intros _ _. exists []; split; constructor.
     - move=> /andP[a_left rest_left] /andP[a_right rest_right].
       destruct(transport _ _ _ _ one a_left a_right)as [b' [one' same]].
       destruct(fields _ _ rest rest_left rest_right)as [outputs' [rest' aligned]].
       exists(b'::outputs');split;[now constructor|cbn;now constructor]. }
   destruct mapped as [results [children' same]]. exists(tInd ind v results). split.
   + apply canc_inductive; assumption.
   + cbn. rw head_fixed. now constructor.
 - cbn in al,bl. move/andP:al=>[a_left b_left]. move/andP:bl=>[a_right b_right].
   destruct(transport _ _ _ _ domain a_left a_right)as [a' [da sa']].
   destruct(transport _ _ _ _ body b_left b_right)as [b1 [db sb']].
   exists(tProd na sa sb a' b1);split;[apply canc_product;assumption|].
   cbn. now constructor.
 - cbn in al,bl. move/andP:al=>[a_left b_left]. move/andP:bl=>[a_right b_right].
   destruct(transport _ _ _ _ domain a_left a_right)as [a' [da sa']].
   destruct(transport _ _ _ _ body b_left b_right)as [b1 [db sb']].
   exists(tLambda na sa sb a' B b1);split;[apply canc_lambda;assumption|].
   cbn. now constructor.
 - destruct(transport _ _ _ _ rest
     (nested_no_ind_occ_reduction wfΣ left left_missing _ _ _ reduced al)
     (nested_no_ind_occ_reduction wfΣ right right_missing _ _ _ reduced bl))as [out [next' same]].
   exists out. split;[eapply canc_reduction; eassumption|exact same].
 - cbn in al,bl. destruct(transport _ _ _ _ rest al bl)as [A1 [rest' same]].
   exists(tUp s s' A1). split;[now apply canc_up|cbn; now constructor].
 - cbn in al,bl. destruct(transport _ _ _ _ rest al bl)as [A1 [rest' same]].
   exists(tUpA upT ups A1). split;[now apply canc_upA|].
   cbn. apply le_upA; [apply arity_shape_map_names|exact same].
Qed.
End Markers.
End PCUICNestedPositivityComparisonAbstractionMarkers.
Export PCUICNestedPositivityComparisonAbstractionMarkers.

(** * PCUICNestedPositivityComparisonMarkerTransport *)

(** Positivity is equivariant under swapping two undeclared inductive names.
    The proof includes nested containers and their universally fresh constructor
    witnesses. It uses closedness, never typing of a symbolic marker head. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICCaseInstantiation PCUICGuardSpecification PCUICAnnotationSkeleton PCUICPositivityReduction.
Import PCUICClosedTyp PCUICWeakeningEnvTyp.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Import Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section CheckedSwap.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (left right : kername)
 (left_missing : lookup_env Σ left = None) (right_missing : lookup_env Σ right = None)
 (cmp:global_env_ext->context->term->term->term->Type)
 (kn : kername) (md : mutual_inductive_body).
Let f := nested_swap_name left right.
Let map_head (h:nesting_head) : nesting_head := (nested_map_inductive f h.1,h.2).
Hypothesis fixed : f kn = kn.
(** Swapping two undeclared names keeps declaredness, hence the recursive
    flags of a renamed binder. *)
Lemma comparison_swap_declared name : nested_declared Σ (f name) = nested_declared Σ name.
Proof.
 unfold f, nested_swap_name, nested_declared.
 destruct (eqb_spec name left) as [e|ne].
 - subst name. rewrite left_missing, right_missing. reflexivity.
 - destruct (eqb_spec name right) as [e|ne'].
   + subst name. rewrite left_missing, right_missing. reflexivity.
   + reflexivity.
Qed.
Lemma comparison_swap_recursive_decl na sA A :
 nested_recursive_decl Σ (vass na sA (nested_map_names f A)) = nested_recursive_decl Σ (vass na sA A).
Proof.
 unfold nested_recursive_decl. cbn. rewrite nested_map_names_all_occ. f_equal.
 apply all_ind_occ_ext. intro name. apply comparison_swap_declared.
Qed.
Lemma comparison_rec_flags_vass_swap Γ Γ' na sA A (flags : nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ) :
 nested_rec_flags Σ (vass na sA (nested_map_names f A) :: Γ') = nested_rec_flags Σ (vass na sA A :: Γ).
Proof.
 cbn. rewrite flags. f_equal. apply nested_rec_flag_congr. unfold nested_decl_flag_equiv; cbn. split; [|split; [|exact I]].
 - rewrite nested_map_names_all_occ. apply all_ind_occ_ext. intro name. apply comparison_swap_declared.
 - intros k n. apply nested_map_names_noccur.
Qed.
Lemma comparison_swap_twice name : f (f name) = name.
Proof. apply nested_swap_name_involutive. Qed.
Lemma comparison_swap_head_twice ind : nested_map_inductive f (nested_map_inductive f ind) = ind.
Proof. apply nested_swap_head_involutive. Qed.
Lemma comparison_swap_arg_absence name t : no_ind_occ name (nested_map_names f t) = no_ind_occ (f name) t.
Proof. apply nested_swap_absence_inverse. Qed.
Lemma comparison_swap_block_occurrence Γ Γ' t : #|Γ'| = #|Γ| ->
 no_block_occ kn Γ' (nested_map_names f t) = no_block_occ kn Γ t.
Proof.
 intro lengths. unfold no_block_occ. rewrite nested_map_names_closed, lengths.
 pose proof (nested_map_names_occurrence f (nested_swap_name_injective left right) kn t) as equal.
 now rewrite fixed in equal; rewrite equal.
Qed.
Lemma comparison_swap_block_arguments Γ Γ' args : #|Γ'| = #|Γ| ->
 All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args -> All (fun occurrence_term => Box (no_block_occ kn Γ' occurrence_term)) (map (nested_map_names f) args).
Proof.
 intros lengths checked. apply All_map. eapply All_impl; [exact checked|].
 intros t present. now rewrite (comparison_swap_block_occurrence Γ Γ' t lengths).
Qed.
Lemma comparison_swap_current_head ind : ind.(inductive_mind) = kn -> nested_map_inductive f ind = ind.
Proof. destruct ind as [name idx]; cbn. intro same; subst name. unfold nested_map_inductive; cbn. now rewrite fixed. Qed.
Lemma comparison_swap_declared_head ind container body :
 declared_inductive Σ ind container body -> nested_map_inductive f ind = ind.
Proof.
 intro declared. eapply (nested_fresh_swap_declared_head left right left_missing right_missing).
 apply declared_inductive_lookup_gen. now apply (declared_inductive_to_gen (wfΣ:=wfΣ)).
Qed.
Lemma comparison_swap_source_fixed ind container body cd T :
 typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
   (nested_constructor_source ind.(inductive_mind) container body cd) T ->
 same_computational_annotations
   (nested_map_names f (nested_constructor_source ind.(inductive_mind) container body cd))
   (nested_constructor_source ind.(inductive_mind) container body cd).
Proof.
 intro typed. apply nested_swap_fresh_skeleton;
 eapply (typing_undeclared_inductive_absent (Σ := (Σ.1,container.(ind_universes)))); [exact wfΣ|exact left_missing|exact typed|exact wfΣ|exact right_missing|exact typed].
Qed.

Lemma comparison_swap_capture_free Γ Γ' t (flags : nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ) :
 nested_capture_free Σ Γ t -> nested_capture_free Σ Γ' (nested_map_names f t).
Proof.
 unfold nested_capture_free. rewrite flags. intro h.
 rewrite <- (nested_capture_free_flags_congr _ _ _ _ (fun k n => eq_sym (nested_map_names_noccur f t k n))). exact h.
Qed.
Fixpoint comparison_positive_argument_swap heads Γ t
 (positive : comparison_positive_argument cmp Σ kn md heads Γ t) {struct positive} :
 closedn #|Γ| t -> forall Γ', #|Γ'| = #|Γ| -> nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 comparison_positive_argument cmp Σ kn md (map map_head heads) Γ' (nested_map_names f t)
with comparison_positive_container_swap heads Γ marker u t
 (positive : comparison_positive_container cmp Σ kn md heads Γ marker u t) {struct positive} :
 closedn #|Γ| t -> forall Γ', #|Γ'| = #|Γ| -> nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 comparison_positive_container cmp Σ kn md (map map_head heads) Γ'
   (nested_map_inductive f marker) u (nested_map_names f t).
Proof.
 - intros closed Γ' lengths flags. destruct positive as
    [heads Γ t absent
    |heads Γ args ind body arity absent selected
    |heads Γ na sa sb A B absent positive
    |heads Γ na s b A B T positive
    |heads Γ t reduct red positive
    |heads Γ ind u args member absent
    |heads Γ ind u args container body nrec declared single independent index foreign
      npars bounded arity absent original_closed captures constructors
    |heads Γ s s' A positive
    |heads Γ upT ups upf positive].
   + apply cpa_closed. now rewrite (comparison_swap_block_occurrence Γ Γ' _ lengths).
   + cbn. rewrite comparison_swap_current_head by exact (proj1 selected).
     eapply cpa_recursive; [now rewrite length_map|eapply comparison_swap_block_arguments; eassumption|exact selected].
   + cbn in closed |- *. apply andb_true_iff in closed as [domain bodyclosed].
     apply cpa_product.
     * now rewrite (comparison_swap_block_occurrence Γ Γ' _ lengths).
     * eapply comparison_positive_argument_swap; [exact positive|exact bodyclosed|cbn; now rewrite lengths|].
       now apply comparison_rec_flags_vass_swap.
   + cbn. apply cpa_let. pose proof (nested_map_names_subst f B [b] 0) as substituted. cbn [map] in substituted. rewrite <- substituted. eapply comparison_positive_argument_swap; [exact positive| |exact lengths|exact flags].
     cbn in closed. apply andb_true_iff in closed as [closed cache].
     apply andb_true_iff in closed as [closed bodyclosed].
     apply andb_true_iff in closed as [value typeclosed].
     apply closedn_subst0; [cbn; now rewrite value|cbn; now rewrite Nat.add_1_r].
   + destruct (nested_fresh_swap_reduction wfΣ left right left_missing right_missing Γ t reduct red)
       as [next [reduces same]].
     eapply cpa_reduction; [eapply positivity_reduction_context; exact reduces|].
     eapply comparison_positive_argument_annotation_transport.
     * eapply comparison_positive_argument_swap; [exact positive| |exact lengths|exact flags].
       eapply positivity_reduction_closed; eassumption.
     * exact same.
     * eapply positivity_reduction_closed; [exact reduces|].
       rewrite nested_map_names_closed. now rewrite lengths.
     * reflexivity.
   + cbn. apply cpa_head.
     * change (In (map_head (ind,u)) (map map_head heads)). now apply in_map.
     * eapply comparison_swap_block_arguments; eassumption.
   + cbn. rewrite (comparison_swap_declared_head ind container body declared).
     eapply cpa_nested with (container:=container) (body:=body) (nrec:=nrec).
     * exact declared.
     * exact single.
     * rewrite firstn_map. rewrite (nested_swap_index_guard wfΣ left right left_missing right_missing kn ind container body u _ fixed declared). exact independent.
     * exact index.
     * exact foreign.
     * exact npars.
     * exact bounded.
     * now rewrite length_map.
     * rewrite skipn_map. eapply comparison_swap_block_arguments; eassumption.
     * cbn. rewrite forallb_map. eapply forallb_impl; [|exact original_closed].
       intros term present. now rewrite nested_map_names_closed, lengths.
     * unfold nested_capture_free.
       rewrite (nested_capture_free_flags_congr _ _ _ (nested_map_names f (tInd ind u args)));
         [exact (comparison_swap_capture_free _ _ (tInd ind u args) flags captures)|intros; reflexivity].
     * intros marker missing different zero fresh_heads fresh_args fresh_sources.
       set (oldmarker := nested_map_inductive f marker).
       assert (old_missing : lookup_env Σ oldmarker.(inductive_mind) = None).
       { apply (nested_swap_missing left right left_missing right_missing). exact missing. }
       assert (old_different : oldmarker.(inductive_mind) <> kn).
       { intro equal. apply different. change (f marker.(inductive_mind) = kn) in equal.
         apply (f_equal f) in equal. change (f (f marker.(inductive_mind)) = f kn) in equal.
         rewrite comparison_swap_twice, fixed in equal. exact equal. }
       assert (old_heads : All (fun h => Box (oldmarker.(inductive_mind) <> h.1.(inductive_mind))) heads).
       { apply All_map_inv in fresh_heads. eapply All_impl; [exact fresh_heads|].
         intros [h hu] [excludes]. constructor. intro equal. apply excludes. cbn in equal |- *.
         apply (f_equal f) in equal. change (f (f marker.(inductive_mind)) = f h.(inductive_mind)) in equal.
         now rewrite comparison_swap_twice in equal. }
       assert (old_args : All (fun occurrence_term => Box (no_ind_occ oldmarker.(inductive_mind) occurrence_term)) args).
       { apply All_map_inv in fresh_args. eapply All_impl; [exact fresh_args|].
         intros term present. cbn beta in present. now rewrite comparison_swap_arg_absence in present. }
       assert (typed_sources : All (fun cd => ∑ T,
         typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
           (nested_constructor_source ind.(inductive_mind) container body cd) T) body.(ind_ctors)).
       { destruct ind as [name idx]. cbn in index. subst idx.
         exact (nested_declared_body_sources_typed (wfΣ:=wfΣ) _ _ _ declared). }
       assert (old_sources : All (fun cd => Box (no_ind_occ oldmarker.(inductive_mind)
          (nested_constructor_source ind.(inductive_mind) container body cd))) body.(ind_ctors)).
       { pose proof (All_mix typed_sources fresh_sources) as together.
         eapply All_impl; [exact together|]. intros cd [[T typed] [present]]. constructor.
         apply nested_swap_absence_fresh; [| |exact present];
         eapply (typing_undeclared_inductive_absent (Σ := (Σ.1,container.(ind_universes)))); [exact wfΣ|exact left_missing|exact typed|exact wfΣ|exact right_missing|exact typed]. }
       specialize (constructors oldmarker old_missing old_different zero old_heads old_args old_sources).
       assert (container_fixed : f ind.(inductive_mind) = ind.(inductive_mind)).
       { pose proof (comparison_swap_declared_head ind container body declared) as equal.
         exact (f_equal inductive_mind equal). }
       set (variables := firstn nrec (List.rev (List.seq 0 container.(ind_npars)))).
       assert (formals : firstn nrec (to_extended_list (smash_context [] container.(ind_params))) = map tRel variables).
       { apply nested_constructor_formal_parameters. symmetry; exact npars. }
       assert (count : #|firstn container.(ind_npars) args| = #|smash_context [] container.(ind_params)|).
       { rewrite length_firstn, smash_context_length, <- npars. apply Nat.min_l.
         rewrite arity, (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared), <- npars. cbn. lia. }
       revert constructors typed_sources. generalize body.(ind_ctors). fix fields 2.
       intros cds constructors typed_sources. destruct constructors as [|cd cds [abstracted [abstracts positive]] rest].
       -- constructor.
       -- destruct (nested_all_uncons typed_sources) as [[T typed] rest_typed].
          assert(source_left:no_ind_occ left (nested_constructor_source ind.(inductive_mind) container body cd)).
          { eapply(typing_undeclared_inductive_absent (Σ:=(Σ.1,container.(ind_universes))));eassumption. }
          assert(source_right:no_ind_occ right (nested_constructor_source ind.(inductive_mind) container body cd)).
          { eapply(typing_undeclared_inductive_absent (Σ:=(Σ.1,container.(ind_universes))));eassumption. }
          destruct(comparison_abstraction_swap (Σ:=(Σ.1,container.(ind_universes)))
            wfΣ left right left_missing right_missing cmp ind oldmarker (abstract_ind_instance container) nrec
            _ _ _ _ abstracts source_left source_right)as [final [abstract_final same_final]].
          change (comparison_abstract_nested_constructor cmp (Σ.1,container.(ind_universes)) ind
            (nested_map_inductive f (nested_map_inductive f marker)) (abstract_ind_instance container) nrec
            (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
            (smash_context [] container.(ind_params))
            (nested_constructor_source ind.(inductive_mind) container body cd) final) in abstract_final.
          rewrite comparison_swap_head_twice in abstract_final.
          constructor; [exists final; split; [exact abstract_final|]|now apply fields].
          assert (open_count : #|nested_open_arguments container nrec args| = #|smash_context [] container.(ind_params)|).
          { rewrite nested_open_arguments_length; [|exact bounded|].
            - rewrite smash_context_length, <- npars. reflexivity.
            - revert count. rewrite length_firstn, smash_context_length, <- npars. lia. }
          assert (source_closed : closedn #|nested_open_arguments container nrec args|
            (nested_constructor_source ind.(inductive_mind) container body cd)).
          { rewrite open_count. exact (subject_closed (Σ := (Σ.1,container.(ind_universes))) (wfΣ:=wfΣ) typed). }
          assert (instance_closed : closedn #|Γ ,,, nested_open_context u container nrec args|
            (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted)).
          { eapply nested_comparison_constructor_instance_closed; [exact abstracts|exact source_closed|].
            rewrite app_context_length, (nested_open_context_length u container nrec args npars).
            apply nested_open_arguments_closed. exact original_closed. }
          assert (open_lengths : #|Γ' ,,, nested_open_context u container nrec (map (nested_map_names f) args)| =
            #|Γ ,,, nested_open_context u container nrec args|).
          { rewrite !app_context_length, (nested_open_context_length u container nrec args npars)
, (nested_open_context_length u container nrec (map _ args) npars), lengths. reflexivity. }
          assert (open_flags : nested_rec_flags Σ (Γ' ,,, nested_open_context u container nrec (map (nested_map_names f) args)) =
            nested_rec_flags Σ (Γ ,,, nested_open_context u container nrec args)).
          { rewrite !nested_rec_flags_app, flags. unfold nested_open_context.
            rewrite firstn_map, <- map_rev. apply nested_rec_flags_subst_context_names.
            intro term. rewrite nested_map_names_all_occ. apply all_ind_occ_ext; intro name. apply comparison_swap_declared. }
          pose proof (comparison_positive_container_swap _ _ _ _ _ positive instance_closed _ open_lengths open_flags) as swapped.
          change (comparison_positive_container cmp Σ kn md
            ((nested_map_inductive f (nested_map_inductive f marker),u)::map map_head heads)
            (Γ' ,,, nested_open_context u container nrec (map (nested_map_names f) args))
            (nested_map_inductive f (nested_map_inductive f marker)) u
            (nested_map_names f (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted))) in swapped.
          rewrite comparison_swap_head_twice in swapped.
          rewrite nested_open_arguments_map_names.
          eapply comparison_positive_container_annotation_transport; [exact swapped| | |reflexivity].
          ++ apply nested_map_instance_erasure.
             ** apply All2_refl. intros; apply lift_erasure_refl.
             ** exact same_final.
          ++ eapply nested_comparison_constructor_instance_closed; [exact abstract_final| |].
             ** rewrite length_map. exact source_closed.
             ** rewrite forallb_map, app_context_length, (nested_open_context_length u container nrec (map _ args) npars).
                eapply forallb_impl; [|exact (nested_open_arguments_closed container nrec args _ original_closed)].
                intros term _ present. now rewrite nested_map_names_closed, lengths.
   + cbn in closed |- *. apply cpa_up.
     eapply comparison_positive_argument_swap; [exact positive|exact closed|exact lengths|exact flags].
   + cbn in closed |- *. apply andb_and in closed as [_ closed]. apply cpa_upA.
     eapply comparison_positive_argument_swap; [exact positive|exact closed|exact lengths|exact flags].
 - intros closed Γ' lengths flags. destruct positive as
    [heads Γ marker u args absent
    |heads Γ marker u na sa sb A B argument body
    |heads Γ marker u na s b A B T positive
    |heads Γ marker u t reduct red positive].
   + cbn. apply cpc_conclusion. eapply comparison_swap_block_arguments; eassumption.
   + cbn in closed |- *. apply andb_true_iff in closed as [domain bodyclosed]. apply cpc_product.
     * eapply comparison_positive_argument_swap; [exact argument|exact domain|exact lengths|exact flags].
     * eapply comparison_positive_container_swap; [exact body|exact bodyclosed|cbn; now rewrite lengths|].
       now apply comparison_rec_flags_vass_swap.
   + cbn. apply cpc_let. pose proof (nested_map_names_subst f B [b] 0) as substituted. cbn [map] in substituted. rewrite <- substituted. eapply comparison_positive_container_swap; [exact positive| |exact lengths|exact flags].
     cbn in closed. apply andb_true_iff in closed as [closed cache].
     apply andb_true_iff in closed as [closed bodyclosed].
     apply andb_true_iff in closed as [value typeclosed].
     apply closedn_subst0; [cbn; now rewrite value|cbn; now rewrite Nat.add_1_r].
   + destruct (nested_fresh_swap_reduction wfΣ left right left_missing right_missing Γ t reduct red)
       as [next [reduces same]].
     eapply cpc_reduction; [eapply positivity_reduction_context; exact reduces|].
     eapply comparison_positive_container_annotation_transport.
     * eapply comparison_positive_container_swap; [exact positive| |exact lengths|exact flags].
       eapply positivity_reduction_closed; eassumption.
     * exact same.
     * eapply positivity_reduction_closed; [exact reduces|].
       rewrite nested_map_names_closed. now rewrite lengths.
     * reflexivity.
Defined.
Theorem comparison_positive_constructor_swap i Γ t
 (positive : comparison_positive_constructor cmp Σ kn md i Γ t) :
 closedn #|Γ| t -> forall Γ', #|Γ'| = #|Γ| -> nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 comparison_positive_constructor cmp Σ kn md i Γ' (nested_map_names f t).
Proof.
 induction positive; intros closed Γ' lengths flags.
 - cbn. rewrite comparison_swap_current_head by reflexivity. apply cpc_outer_conclusion.
   eapply comparison_swap_block_arguments; eassumption.
 - cbn in closed |- *. apply andb_true_iff in closed as [domain bodyclosed]. apply cpc_outer_product.
   + eapply (comparison_positive_argument_swap []); eassumption.
   + apply IHpositive; [exact bodyclosed|cbn; now rewrite lengths|].
     now apply comparison_rec_flags_vass_swap.
 - cbn. apply cpc_outer_let.
   pose proof (nested_map_names_subst f B [b] 0) as substituted.
   cbn [map] in substituted. rewrite <- substituted. apply IHpositive; [|exact lengths|exact flags].
   cbn in closed. apply andb_true_iff in closed as [closed cache].
   apply andb_true_iff in closed as [closed bodyclosed].
   apply andb_true_iff in closed as [value typeclosed].
   apply closedn_subst0; [cbn; now rewrite value|cbn; now rewrite Nat.add_1_r].
Qed.
End CheckedSwap.
