(* Distributed under the terms of the MIT license. *)
(** Elimination permissions and universe bounds survive recovery of fields. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import TemplateIndCheck PCUICTelescopeType TemplateEnvUniverses.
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

Theorem recovered_constructor_sort_check {cf : checker_flags} (Σ : global_env_ext) kelim us us' finite s
    (equal : All2 (All2 (compare_sort Σ Conv)) us us')
    (checked : check_ind_sorts Σ kelim us finite s) :
  check_ind_sorts Σ kelim us' finite s.
Proof.
  destruct checked as [permission bounds]. split.
  - destruct permission as [allowed|[absent empty]]; [now left|].
    right. split; [exact absent|]. subst us. inversion equal. reflexivity.
  - destruct (equal_constructor_elimination _ finite _ _ equal) as [sprop prop].
    destruct s; cbn in bounds |- *.
    + now rw -sprop.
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
    (Σ : global_env_ext) kelim us finite s
    (typed : check_ind_sorts Σ kelim us finite s) :
  {checked & check_ind_sorts_dec Σ kelim us finite s = inl checked}.
Proof.
  destruct (check_ind_sorts_dec Σ kelim us finite s) as [checked|failed].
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
    (sorts : check_ind_sorts Σ body.(ind_kelim) sourceus source.(ind_finite) body.(ind_sort)) :
  check_ind_sorts Σ body.(ind_kelim) (cstrs_univs raws checked)
    source.(ind_finite) body.(ind_sort).
Proof.
  rw checked_constructor_sorts.
  pose proof (agreement := recovered_constructor_sorts _ _ _ _ _ parameters arguments).
  rw (source_constructor_sorts _ _ _ _ _ _ _ _ typed) in agreement.
  eapply recovered_constructor_sort_check; [|exact sorts].
  eapply All2_symmetry; [|exact agreement].
  intros xs ys related. eapply All2_symmetry; [|exact related].
  intros x y equal. now symmetry.
Qed.
