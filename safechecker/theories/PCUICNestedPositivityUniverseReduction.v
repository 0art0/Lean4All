(* Distributed under the terms of the MIT license. *)
(** Universe instantiation preserves selected positivity steps, reduction chains,
    and constructor-abstraction witnesses. These are structural results: neither
    source nor abstracted output needs a typing judgment. Term substitution is handled in
    PCUICNestedPositivitySubstitutionReduction; normalization under binders
    remains separate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICClosed
 PCUICUnivSubst PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce PCUICPositivityPreservation.
From Stdlib Require Import ssreflect ssrbool.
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
 all: first [ apply IHt | destruct k; cbn; [reflexivity|apply IHt2] | apply IHt3 ].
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
 |p u pars s c c' step ih].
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
 |parameters Γ s s' A A' body].
 - apply anc_closed. now rw no_ind_occ_subst_instance.
 - cbn. rw -skipn_map. apply anc_recursive.
   + rw firstn_map. apply All2_map. eapply All2_impl; [exact uniform|].
     intros a b [r [reduced up]]. exists r@[instance]. split.
     * eapply (up_reduct_map _ _ _ _ (fun t => t@[instance])); [intros; do 2 eexists; reflexivity| |exact reduced].
       intros x y step. apply up_reduct_red. eapply positivity_reduction_context.
       exact(nested_positivity_reduction_instance Σ instance Γ x y step).
     * exact (up_of_map (fun t => t@[instance]) ltac:(intros; do 2 eexists; reflexivity) _ _ up).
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
Qed.
End Abstraction.
