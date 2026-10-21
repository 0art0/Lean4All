(* Distributed under the terms of the MIT license. *)
(** Elimination permissions and universe bounds survive recovery of fields. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import TemplateIndCheck PCUICTelescopeType TemplateEnvUniverses TemplateBidirectional TemplateEnvWalk TemplateBlockReadback TemplateConstructorReadback.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast AstUtils.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma equal_sort_classification φ s s'
    (equal : compare_sort φ Conv s s') :
  Sort.is_sprop s = Sort.is_sprop s' /\
  Sort.is_propositional s = Sort.is_propositional s'.
Proof. destruct s, s'; cbn in equal |- *; intuition. Qed.

Lemma equal_argument_sort_tests φ us us'
    (equal : All2 (compare_sort φ Conv) us us') :
  forallb Sort.is_sprop us = forallb Sort.is_sprop us' /\
  forallb Sort.is_propositional us = forallb Sort.is_propositional us'.
Proof.
  induction equal as [|s s' us us' sorts equal ih]; cbn; [auto|].
  destruct (equal_sort_classification _ _ _ sorts), ih.
  now rw H H0 H1 H2.
Qed.



Lemma equal_constructor_elimination φ finite us us'
    (equal : All2 (All2 (compare_sort φ Conv)) us us') :
  elim_sort_sprop_ind finite us = elim_sort_sprop_ind finite us' /\
  elim_sort_prop_ind finite us = elim_sort_prop_ind finite us'.
Proof.
  destruct equal as [|s s' rest rest' sorts tail]; [auto|].
  destruct tail as [|t t' rest rest' sorts' tail]; [|auto].
  cbn. destruct (equal_argument_sort_tests _ _ _ sorts).
  now rw H H0.
Qed.

Lemma equal_argument_bounds φ us us' s
    (equal : All2 (compare_sort φ Conv) us us')
    (bounded : Forall (fun u => leq_sort φ u s) us) :
  Forall (fun u => leq_sort φ u s) us'.
Proof.
  induction equal as [|u u' us us' sorts equal ih]; [constructor|].
  inversion bounded; subst. constructor; [|now apply ih].
  eapply leq_sort_trans; [|eassumption].
  apply eq_leq_sort. symmetry. exact sorts.
Qed.

Lemma equal_constructor_bounds φ us us' s
    (equal : All2 (All2 (compare_sort φ Conv)) us us')
    (bounded : check_constructors_smaller φ us s) :
  check_constructors_smaller φ us' s.
Proof.
  induction equal as [|u u' us us' sorts equal ih]; [constructor|].
  inversion bounded; subst. constructor.
  - eapply equal_argument_bounds; eassumption.
  - now apply ih.
Qed.

Lemma adapted_rel k t (adapted : template_adaptation (Ast.tRel k) t) :
  t = Ast.tRel k.
Proof.
  remember (Ast.tRel k) as raw eqn:shape in adapted.
  induction adapted; try discriminate shape; try congruence.
  destruct args as [|argument args].
  - cbn in shape.
    match goal with h : All2 template_adaptation [] _ |- _ => depelim h end.
    cbn. now apply IHadapted.
  - destruct f; discriminate shape.
Qed.

Lemma erased_rel_source t k : trans t = Ast.tRel k -> t = tRel k.
Proof.
  destruct t; cbn [trans]; try discriminate.
  - intro equal. now injection equal as <-.
  - destruct (trans t3); discriminate.
  - destruct args; discriminate.
  - destruct args; discriminate.
  - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma adapted_indices_preserve_variables xs ys k :
  All2 template_adaptation (map trans xs) (map trans ys) ->
  In (tRel k) xs -> In (tRel k) ys.
Proof.
  induction xs as [|x xs ih] in ys |- *; destruct ys as [|y ys];
    cbn; intros adapted present; try contradiction; try (depelim adapted).
  destruct present as [equal|present].
  - subst x. left. apply erased_rel_source. now apply adapted_rel.
  - right. now apply ih.
Qed.

Lemma adapted_context_data_field Γ Δ k d :
  context_adaptation template_adaptation (trans_local Γ) (trans_local Δ) ->
  nth_error Δ k = Some d -> d.(decl_body) = None ->
  d.(decl_name).(binder_relevance) = Relevant ->
  exists e, nth_error Γ k = Some e /\ e.(decl_body) = None /\
    e.(decl_name).(binder_relevance) = Relevant.
Proof.
  induction Δ as [|[na value A sd] Δ ih] in Γ, k, d |- *.
  - intros adapted selected. destruct k; discriminate selected.
  - intros adapted selected body relevant.
    destruct Γ as [|[rawna rawvalue rawA rawsort] Γ]; [depelim adapted|].
    depelim adapted.
    match goal with h : decl_adaptation template_adaptation _ _ |- _ =>
      destruct h as [names [values types]] end.
    cbn in names, values. subst rawna.
    destruct k as [|k].
    + cbn in selected. injection selected as <-. cbn in body, relevant. subst value.
      destruct rawvalue; cbn in values; [contradiction|].
      eexists. repeat split; eassumption || reflexivity.
    + destruct (ih Γ k d adapted selected body relevant) as [e [found [empty rel]]].
      exists e. repeat split; assumption.
Qed.

Lemma constructor_indices_cover_adaptation source target :
  context_adaptation template_adaptation (trans_local source.(cstr_args))
    (trans_local target.(cstr_args)) ->
  All2 template_adaptation (map trans source.(cstr_indices)) (map trans target.(cstr_indices)) ->
  constructor_indices_cover source -> constructor_indices_cover target.
Proof.
  intros contexts indices covered k d selected body relevant.
  destruct (adapted_context_data_field _ _ _ _ contexts selected body relevant)
    as [e [found [empty rel]]].
  eapply adapted_indices_preserve_variables; [exact indices|].
  exact (covered k e found empty rel).
Qed.

Lemma constructor_readback_preserves_indices kn ninds (params sourceparams : context) u source target :
  #|params| = #|sourceparams| ->
  constructor_readback kn ninds params u
    (trans_constructor_body kn ninds #|sourceparams| u source) target ->
  constructor_indices_cover source -> constructor_indices_cover target.
Proof.
  intros lengths [names [arity [fields [indices types]]]] covered.
  rw lengths (proj1 (translated_constructor_naming kn ninds #|sourceparams| u source)) in fields.
  rw lengths (proj1 (proj2 (translated_constructor_naming kn ninds #|sourceparams| u source))) in indices.
  apply (constructor_indices_cover_adaptation source target fields); [|exact covered].
  now apply All2_map_right.
Qed.

Lemma recovered_sprop_elimination kelim source target :
  All2 (fun cd cd' => constructor_indices_cover cd -> constructor_indices_cover cd') source target ->
  check_sprop_elimination kelim source -> check_sprop_elimination kelim target.
Proof.
  intros related checked. destruct kelim as [[| |]|]; cbn in checked |- *; try exact I.
  all: destruct related as [|cd cd' rest rest' cover related]; [exact I|];
    destruct related; [now apply cover|contradiction].
Qed.

Theorem recovered_constructor_sort_check {cf : checker_flags} (Σ : global_env_ext) kelim ctors ctors' us us' finite s
    (equal : All2 (All2 (compare_sort Σ Conv)) us us')
    (constructors : All2 (fun cd cd' => constructor_indices_cover cd -> constructor_indices_cover cd') ctors ctors')
    (checked : check_ind_sorts Σ kelim ctors us finite s) :
  check_ind_sorts Σ kelim ctors' us' finite s.
Proof.
  destruct checked as [permission bounds]. split.
  - destruct permission as [allowed|[absent empty]]; [now left|].
    right. split; [exact absent|]. subst us. inversion equal. reflexivity.
  - destruct (equal_constructor_elimination _ finite _ _ equal) as [sprop prop].
    destruct s; cbn in bounds |- *.
    + exact (recovered_sprop_elimination kelim ctors ctors' constructors bounds).
    + now rw -prop.
    + eapply equal_constructor_bounds; eassumption.
Qed.

Lemma constructor_context_sorts {cf : checker_flags} (Σ : global_env_ext) Γ Δ us
    (typed : sorts_local_ctx (lift_typing typing) Σ Γ Δ us) :
  assumption_sorts Δ = us.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih] in us, typed |- *; cbn in *.
  - destruct us; [reflexivity|contradiction].
  - exact (ih _ typed.1).
  - destruct us as [|u us]; [contradiction|].
    destruct typed as [tail [_ equal]]. now rw (ih _ tail) equal.
Qed.

Lemma converted_context_sorts {cf : checker_flags} (Σ : global_env_ext) Γ Γ'
    (converted : conv_ctx Σ Γ Γ') :
  All2 (compare_sort Σ Conv) (assumption_sorts Γ) (assumption_sorts Γ').
Proof.
  induction converted; [constructor|].
  destruct p; cbn; [now constructor|assumption].
Qed.

Lemma converted_field_sorts {cf : checker_flags} (Σ : global_env_ext)
    params params' args args'
    (parameters : conv_ctx Σ params params')
    (arguments : conv_ctx Σ (params ,,, args) (params' ,,, args')) :
  All2 (compare_sort Σ Conv) (assumption_sorts args) (assumption_sorts args').
Proof.
  pose proof (fields := (All2_fold_app_inv_l _ _ _ _
    (All2_fold_length parameters) arguments).2).
  clear arguments. induction fields; [constructor|].
  destruct p; cbn; [now constructor|assumption].
Qed.

Lemma constructor_sort_decision_complete {cf : checker_flags}
    (Σ : global_env_ext) kelim ctors us finite s
    (typed : check_ind_sorts Σ kelim ctors us finite s) :
  {checked & check_ind_sorts_dec Σ kelim ctors us finite s = inl checked}.
Proof.
  destruct (check_ind_sorts_dec Σ kelim ctors us finite s) as [checked|failed].
  - exists checked. reflexivity.
  - exfalso. exact (failed typed).
Qed.

Lemma checked_constructor_sorts {cf : checker_flags} {Σ : global_env_ext}
    {kn ninds i u params indices s r} raws
    (checked : All (@checked_constructor cf Σ kn ninds i u params indices s r) raws) :
  cstrs_univs raws checked = map (fun cd => assumption_sorts cd.(cstr_args))
    (cstrs_bodies raws checked).
Proof.
  induction raws in checked |- *; cbn; [reflexivity|].
  now rw IHraws.
Qed.

Lemma recovered_constructor_sorts {cf : checker_flags} (Σ : global_env_ext)
    params sourceparams rebuilt original
    (parameters : conv_ctx Σ params sourceparams)
    (arguments : All2 (fun cd cd' =>
      conv_ctx Σ (params ,,, cd.(cstr_args)) (sourceparams ,,, cd'.(cstr_args)))
      rebuilt original) :
  All2 (All2 (compare_sort Σ Conv))
    (map (fun cd => assumption_sorts cd.(cstr_args)) rebuilt)
    (map (fun cd => assumption_sorts cd.(cstr_args)) original).
Proof.
  induction arguments as [|cd cd' cds cds' related arguments ih]; cbn; [constructor|].
  constructor; [|exact ih].
  exact (converted_field_sorts Σ params sourceparams _ _ parameters related).
Qed.

Lemma source_constructor_sorts {cf : checker_flags} (Σ : global_env_ext)
    kn m i body indices cds us
    (typed : All2 (on_constructor (lift_typing typing) Σ kn m i body indices) cds us) :
  map (fun cd => assumption_sorts cd.(cstr_args)) cds = us.
Proof.
  induction typed as [|cd universes cds us constructor tail ih]; cbn; [reflexivity|].
  now rw (constructor_context_sorts _ _ _ _ constructor.(on_cargs)) ih.
Qed.

(** Apply the preservation theorem to the exact universe list assembled by
    the constructor checker. *)
Theorem checked_constructor_sort_check {cf : checker_flags} (Σ : global_env_ext)
    kn source target i body indices sourcectors sourceus
    ninds u params recoveredindices s r raws
    (checked : All (@checked_constructor cf (arities_env Σ kn target)
      kn ninds i u params recoveredindices s r) raws)
    (typed : All2 (on_constructor (lift_typing typing) Σ kn source i body indices)
      sourcectors sourceus)
    (parameters : conv_ctx (arities_env Σ kn target) params source.(ind_params))
    (arguments : All2 (fun cd cd' =>
      conv_ctx (arities_env Σ kn target) (params ,,, cd.(cstr_args))
        (source.(ind_params) ,,, cd'.(cstr_args)))
      (cstrs_bodies raws checked) sourcectors)
    (raws_source : raws = map (trans_constructor_body kn ninds #|source.(ind_params)| u) sourcectors)
    (sorts : check_ind_sorts Σ body.(ind_kelim) sourcectors sourceus source.(ind_finite) body.(ind_sort)) :
  check_ind_sorts Σ body.(ind_kelim) (cstrs_bodies raws checked) (cstrs_univs raws checked)
    source.(ind_finite) body.(ind_sort).
Proof.
  rw checked_constructor_sorts.
  pose proof (agreement := recovered_constructor_sorts _ _ _ _ _ parameters arguments).
  rw (source_constructor_sorts _ _ _ _ _ _ _ _ typed) in agreement.
  eapply recovered_constructor_sort_check; [| |exact sorts].
  2: {
    assert (lengths : #|params| = #|source.(ind_params)|) by exact (All2_fold_length parameters).
    subst raws. clear arguments agreement typed sorts parameters.
    induction sourcectors as [|cd cds ih] in checked |- *; cbn; [constructor|].
    constructor.
    - intro covered. destruct (cc_read (All_hd checked)) as [read].
      exact (constructor_readback_preserves_indices kn ninds params
        source.(ind_params) u cd _ lengths read covered).
    - exact (ih (All_tl checked)). }

  eapply All2_symmetry; [|exact agreement].
  intros xs ys related. eapply All2_symmetry; [|exact related].
  intros x y equal. now symmetry.
Qed.
