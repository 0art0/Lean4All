(* Distributed under the terms of the MIT license. *)
(** Positivity reduction is equivariant, modulo annotation caches, under a
    permutation of two undeclared inductive names. The environment obligations
    are derived from checked declarations rather than postulated. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
 PCUICLiftSubst PCUICCases PCUICClosed PCUICTyping PCUICGuardSpecification PCUICGlobalEnv PCUICAnnotationSkeleton PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton
 PCUICNestedPositivityRenaming PCUICNestedPositivityFreshness PCUICNestedPositivityMarkerContexts PCUICPositivityPreservation.
Local Open Scope type_scope.

Definition nested_map_annot f (a : app_annot) :=
 mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
 (nested_map_names f a.(aa_dom)) (nested_map_names f a.(aa_cod))
 (nested_map_names f a.(aa_arg)).
Definition nested_map_def f (d : BasicAst.def Sort.t term) := map_def (nested_map_names f) (nested_map_names f) d.
Lemma nested_map_names_mkApps f t args :
 nested_map_names f (mkApps t args) =
 mkApps (nested_map_names f t) (map (nested_map_annot f) args).
Proof. induction args in t |- *; cbn; [reflexivity|]. now rewrite IHargs. Qed.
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
 all: first [ apply IHt | destruct k; cbn; [reflexivity|apply IHt2] | apply IHt3 ].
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
Lemma nested_map_names_isApp f t : isApp (nested_map_names f t) = isApp t.
Proof. destruct t; reflexivity. Qed.
Lemma nested_map_names_decompose f t :
 decompose_app (nested_map_names f t) =
 (nested_map_names f (fst (decompose_app t)), map (nested_map_annot f) (snd (decompose_app t))).
Proof.
 destruct (decompose_app t) as [head args] eqn:shape; cbn.
 pose proof (decompose_app_notApp _ _ _ shape) as nonapp.
 apply decompose_app_inv in shape. subst t. rewrite nested_map_names_mkApps.
 apply decompose_app_mkApps. now rewrite nested_map_names_isApp, nonapp.
Qed.
Lemma nested_map_names_fix_spine f t : fix_spine (nested_map_names f t) = fix_spine t.
Proof. unfold fix_spine. rewrite nested_map_names_decompose; cbn.
 destruct (fst (decompose_app t)); reflexivity. Qed.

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

Lemma nested_map_names_context_count f (Γ : context) :
 context_assumptions (map (map_decl (nested_map_names f)) Γ) = context_assumptions Γ.
Proof. induction Γ as [|[na [b|] A s] Γ ih]; cbn; congruence. Qed.
Lemma nested_map_names_extended_subst f Γ k :
 map (nested_map_names f) (extended_subst Γ k) =
 extended_subst (map_context (nested_map_names f) Γ) k.
Proof.
 induction Γ as [|[na [b|] A s] Γ ih] in k |- *; cbn; [reflexivity| |].
 - rewrite nested_map_names_subst, nested_map_names_lift, !ih.
   rewrite !extended_subst_length.
   rewrite nested_map_names_context_count.
   now rewrite length_map.
 - now rewrite ih.
Qed.
Lemma nested_map_names_expand_lets f Γ t :
 nested_map_names f (expand_lets Γ t) =
 expand_lets (map_context (nested_map_names f) Γ) (nested_map_names f t).
Proof.
 unfold expand_lets, expand_lets_k.
 rewrite nested_map_names_subst, nested_map_names_lift, nested_map_names_extended_subst.
 now rewrite context_assumptions_map, map_context_length.
Qed.
Lemma nested_map_names_subst_context f values k Γ :
 map_context (nested_map_names f) (subst_context values k Γ) =
 subst_context (map (nested_map_names f) values) k (map_context (nested_map_names f) Γ).
Proof.
 rewrite !subst_context_alt, map_context_length.
 unfold map_context. rewrite map_mapi, mapi_map. apply mapi_ext.
 intros i [na [b|] A s]; unfold subst_decl, map_decl; cbn;
 now rewrite !nested_map_names_subst.
Qed.
Lemma nested_map_names_instance_context f u Γ :
 map_context (nested_map_names f) (subst_instance u Γ) =
 subst_instance u (map_context (nested_map_names f) Γ).
Proof.
 change (map (map_decl (nested_map_names f))
 (map (map_decl_su (fun s : Sort.t => subst_instance u s) (fun t : term => subst_instance u t)) Γ) =
 map (map_decl_su (fun s : Sort.t => subst_instance u s) (fun t : term => subst_instance u t))
 (map (map_decl (nested_map_names f)) Γ)).
 rewrite !map_map. apply map_ext. intros [na [b|] A s]; unfold map_decl, map_decl_su; cbn;
 now rewrite !nested_map_names_instance.
Qed.

Definition nested_map_predicate f (p : predicate term) : predicate term :=
 {| puinst := p.(puinst); pparams := map (nested_map_names f) p.(pparams);
    pcontext := map_context (nested_map_names f) p.(pcontext);
    preturn := nested_map_names f p.(preturn);
    pindices := map (nested_map_names f) p.(pindices); psort := p.(psort) |}.
Definition nested_map_branch f (br : branch term) : branch term :=
 {| bcontext := map_context (nested_map_names f) br.(bcontext);
    bbody := nested_map_names f br.(bbody) |}.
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
    |na sA sB A B s s' f' a
    |ci p s s' c brs md body lookup relevant
    |p u pars s0 s s' c
    |defs idx pre a suffix s s' x narg fn fixrel unfolds count harg
    |na sA sB A B head head' a notfix step ih
    |ci p c c' brs md body lookup relevant step ih
    |p u pars s c c' step ih].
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
     * apply All2_refl; intros; apply lift_erasure_refl.
     * apply All2_refl; intros; split; [reflexivity|apply lift_erasure_refl].
 - destruct ih as [next [reduces same]]. cbn. eexists. split; [now apply pos_step_proj|].
   cbn. constructor. exact same.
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
