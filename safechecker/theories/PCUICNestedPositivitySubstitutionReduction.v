(* Distributed under the terms of the MIT license. *)
(** Substitution preserves every selected positivity step and reduction chain,
    including declaration-derived case contexts with local definitions and
    recursive-definition unfolding. The structural commutation results need no
    typing of either endpoint. Combined with universe instantiation, they carry
    abstracted-output reductions through actual-parameter substitution and
    preserve nested positivity of the resulting fields. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICClosed
 PCUICLiftSubst PCUICSigmaCalculus PCUICContextSubst PCUICPositivityReduction PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce PCUICNestedPositivityUniverseReduction
 PCUICNestedPositivityPreservation.
From Stdlib Require Import ssreflect ssrbool Lia.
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
 all: first [ apply IHt | destruct n; cbn; [trivial|apply IHt2] | apply IHt3 ].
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

Section Reduction.
Context (Σ:global_env_ext) (values:list term) (offset:nat).
Theorem nested_positivity_step_substitution Γ t result :
 positivity_step Σ Γ t result ->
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
 |p u pars s c c' step ih].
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
   + exact ih.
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
 - cbn. apply pos_step_app; [|exact ih].
   rw (nested_substitution_fix_spine_step _ _ _ _ values offset step). exact notfix.
 - cbn. eapply pos_step_case; eassumption.
 - cbn. apply pos_step_proj. exact ih.
Qed.
Theorem nested_positivity_reduction_substitution Γ t result :
 positivity_reduction Σ Γ t result ->
 positivity_reduction Σ Γ (subst values offset t) (subst values offset result).
Proof. induction 1; [constructor|]. eapply pos_red_step;
 [now apply nested_positivity_step_substitution|exact IHX]. Qed.
End Reduction.

Theorem nested_positivity_step_constructor_instance Σ Γ t result instance actual :
 positivity_step Σ Γ t result ->
 positivity_step Σ Γ (nested_constructor_instance instance actual t)
  (nested_constructor_instance instance actual result).
Proof.
 intro step. unfold nested_constructor_instance.
 apply nested_positivity_step_substitution. now apply nested_positivity_step_instance.
Qed.
Theorem nested_positivity_reduction_constructor_instance Σ Γ t result instance actual :
 positivity_reduction Σ Γ t result ->
 positivity_reduction Σ Γ (nested_constructor_instance instance actual t)
  (nested_constructor_instance instance actual result).
Proof.
 intro steps. unfold nested_constructor_instance.
 apply nested_positivity_reduction_substitution. now apply nested_positivity_reduction_instance.
Qed.
Section PositiveInstantiation.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ) kn (md:mutual_inductive_body) (fresh:lookup_env Σ kn=None).
Lemma nested_positive_instantiated_argument_reduction Δ Γ heads t result instance actual
 (steps:positivity_reduction Σ Δ t result)
 (positive:nested_positive_argument Σ kn md heads Γ(nested_constructor_instance instance actual t)) :
 nested_positive_argument Σ kn md heads Γ(nested_constructor_instance instance actual result).
Proof.
 eapply(nested_positive_argument_reduction wfΣ kn md fresh); [|exact positive].
 eapply positivity_reduction_context. exact(nested_positivity_reduction_constructor_instance Σ Δ t result instance actual steps).
Qed.
Lemma nested_positive_instantiated_container_reduction Δ Γ heads marker u t result instance actual
 (steps:positivity_reduction Σ Δ t result)
 (positive:nested_positive_container Σ kn md heads Γ marker u(nested_constructor_instance instance actual t)) :
 nested_positive_container Σ kn md heads Γ marker u(nested_constructor_instance instance actual result).
Proof.
 eapply(nested_positive_container_reduction kn md); [|exact positive].
 eapply positivity_reduction_context. exact(nested_positivity_reduction_constructor_instance Σ Δ t result instance actual steps).
Qed.
End PositiveInstantiation.
