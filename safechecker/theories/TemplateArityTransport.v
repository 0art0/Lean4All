(* Distributed under the terms of the MIT license. *)
(** The first stage's context agreement in its rebuilt arity environment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICUnivSubst PCUICWeakeningEnv PCUICUnivSubstitutionConv PCUICEquality PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICUnivSubstitutionTyp
  PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICArityContextTransport
  TemplateIndCheck PCUICTelescopeType PCUICArityTypingTransport.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition recovered_arities_block {cf : checker_flags} {Σ : global_env_ext} {kn raw}
    (ar : checked_arities (Σ := Σ) kn raw) :=
  arities_block raw ar.(ar_params)
    [arity_body ar.(ar_params) ar.(ar_shape).(cb_indices) ar.(ar_body).(Ast.Env.ind_sort)
      ar.(ar_body).(Ast.Env.ind_name) ar.(ar_body).(Ast.Env.ind_kelim)
      ar.(ar_body).(Ast.Env.ind_relevance)].

Definition recovered_arities_environment {cf : checker_flags} {Σ : global_env_ext} {kn raw}
    (ar : checked_arities (Σ := Σ) kn raw) :=
  arities_env Σ kn (recovered_arities_block ar).

(** The abstract guard's existing laws cover exact lookup agreement.
    Rebuilding arity annotations changes those lookups, so transport of the
    guard is a separate compatibility condition. *)
Definition arity_guard_compatibility {cf : checker_flags} {Σ : global_env_ext}
    {kn raw} (source : mutual_inductive_body)
    (ar : checked_arities (Σ := Σ) kn raw) : Prop :=
  forall kind Γ ds, guard kind (arities_env Σ kn source) Γ ds ->
    guard kind (recovered_arities_environment ar) Γ ds.

Lemma recovered_arities_context_agreement {cf : checker_flags} {Σ : global_env_ext}
    {kn raw params indices} (ar : checked_arities (Σ := Σ) kn raw)
    (agreement : ∥ conv_ctx Σ
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices)) (params ,,, indices) ∥) :
  ∥ conv_ctx (recovered_arities_environment ar)
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices)) (params ,,, indices) ∥.
Proof.
  pose proof (target_wf := ar.(ar_wf)). destruct target_wf as [target_wf].
  destruct agreement as [agreement]. apply sq.
  exact (conv_ctx_extend_environment target_wf (extends_add_global_decl _ _) agreement).
Qed.

Lemma recovered_arities_target_context {cf : checker_flags} {Σ : global_env_ext}
    {kn raw u} (ar : checked_arities (Σ := Σ) kn raw)
    (valid : on_udecl_prop Σ.1 Σ.2)
    (consistent : consistent_instance_ext (recovered_arities_environment ar) Σ.2 u) :
  ∥ wf_local (recovered_arities_environment ar)
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices))@[u] ∥.
Proof.
  pose proof (target_wf := ar.(ar_wf)). destruct target_wf as [target_wf].
  pose proof (source := ar.(ar_shape).(cb_indices_wf)). destruct source as [source].
  assert (extended : wf_ext_wk (recovered_arities_environment ar)).
  { split; [exact target_wf|exact valid]. }
  apply sq.
  change (wf_local ((recovered_arities_environment ar).1, Σ.2)
    (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices))@[u]).
  eapply (wf_local_subst_instance (Σ := recovered_arities_environment ar)
    (wfΣ := extended) (univs := Σ.2)); [exact consistent|].
  exact (weakening_env_wf_local Σ _ source _ target_wf (extends_add_global_decl _ _)).
Qed.

Lemma recovered_arities_instantiated_agreement {cf : checker_flags} {Σ : global_env_ext}
    {kn raw params indices u} (ar : checked_arities (Σ := Σ) kn raw)
    (valid : on_udecl_prop Σ.1 Σ.2)
    (consistent : consistent_instance_ext (recovered_arities_environment ar) Σ.2 u)
    (agreement : ∥ conv_ctx Σ
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices)) (params ,,, indices) ∥) :
  ∥ conv_ctx (recovered_arities_environment ar)
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices))@[u] (params ,,, indices)@[u] ∥.
Proof.
  pose proof (target_wf := ar.(ar_wf)). destruct target_wf as [target_wf].
  pose proof (target_agreement := recovered_arities_context_agreement ar agreement).
  destruct target_agreement as [target_agreement].
  assert (extended : wf_ext_wk (recovered_arities_environment ar)).
  { split; [exact target_wf|exact valid]. }
  apply sq. exact (conv_ctx_instantiate extended consistent target_agreement).
Qed.

Lemma recovered_arities_source_context {cf : checker_flags} {Σ : global_env_ext}
    {kn raw params indices u} (ar : checked_arities (Σ := Σ) kn raw)
    (valid : on_udecl_prop Σ.1 Σ.2)
    (consistent : consistent_instance_ext (recovered_arities_environment ar) Σ.2 u)
    (source : wf_local Σ (params ,,, indices)) :
  ∥ wf_local (recovered_arities_environment ar) (params ,,, indices)@[u] ∥.
Proof.
  pose proof (target_wf := ar.(ar_wf)). destruct target_wf as [target_wf].
  assert (extended : wf_ext_wk (recovered_arities_environment ar)).
  { split; [exact target_wf|exact valid]. }
  apply sq.
  change (wf_local ((recovered_arities_environment ar).1, Σ.2)
    (params ,,, indices)@[u]).
  eapply (wf_local_subst_instance (Σ := recovered_arities_environment ar)
    (wfΣ := extended) (univs := Σ.2)); [exact consistent|].
  exact (weakening_env_wf_local Σ _ source _ target_wf (extends_add_global_decl _ _)).
Qed.

Lemma recovered_arities_ambient_agreement {cf : checker_flags} {Σ : global_env_ext}
    {kn raw params indices u Γ} (ar : checked_arities (Σ := Σ) kn raw)
    (valid : on_udecl_prop Σ.1 Σ.2)
    (consistent : consistent_instance_ext (recovered_arities_environment ar) Σ.2 u)
    (base : ∥ wf_local (recovered_arities_environment ar) Γ ∥)
    (source : wf_local Σ (params ,,, indices))
    (agreement : ∥ conv_ctx Σ
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices)) (params ,,, indices) ∥) :
  ∥ wf_local (recovered_arities_environment ar) (Γ ,,, (params ,,, indices)@[u]) *
    (wf_local (recovered_arities_environment ar)
      (Γ ,,, (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices))@[u]) *
    conv_ctx (recovered_arities_environment ar)
      (Γ ,,, (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices))@[u])
      (Γ ,,, (params ,,, indices)@[u])) ∥.
Proof.
  pose proof (target_wf := ar.(ar_wf)). destruct target_wf as [target_wf].
  destruct base as [base].
  pose proof (source_local := recovered_arities_source_context ar valid consistent source).
  destruct source_local as [source_local].
  pose proof (target_local := recovered_arities_target_context ar valid consistent).
  destruct target_local as [target_local].
  pose proof (related := recovered_arities_instantiated_agreement ar valid consistent agreement).
  destruct related as [related]. apply sq. split.
  - exact (closed_context_under_context target_wf base source_local).
  - split.
    + exact (closed_context_under_context target_wf base target_local).
    + exact (conv_ctx_closed_under_context target_wf base target_local source_local related).
Qed.

(** The recursive argument certificates are the induction hypotheses when
    transporting a source term through the reconstructed arity declaration. *)
Lemma recovered_inductive_head_typing {cf : checker_flags} {Σ : global_env_ext}
    {kn raw params indices u Γ args} (ar : checked_arities (Σ := Σ) kn raw)
    (same_universes : Σ.2 = raw.(Ast.Env.ind_universes))
    (valid : on_udecl_prop Σ.1 Σ.2)
    (consistent : consistent_instance_ext (recovered_arities_environment ar) Σ.2 u)
    (base : ∥ wf_local (recovered_arities_environment ar) Γ ∥)
    (source : wf_local Σ (params ,,, indices))
    (agreement : ∥ conv_ctx Σ
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices)) (params ,,, indices) ∥)
    (arguments : ∥ ctx_inst (typing (recovered_arities_environment ar)) Γ args
      (List.rev ((params ,,, indices)@[u])) ∥) :
  ∥ typing (recovered_arities_environment ar) Γ (tInd (mkInd kn 0) u args)
      (tSort ar.(ar_body).(Ast.Env.ind_sort)@[u]) ∥.
Proof.
  pose proof (target_wf := ar.(ar_wf)). destruct target_wf as [target_wf].
  pose proof (ambient := recovered_arities_ambient_agreement ar valid consistent
    base source agreement).
  destruct ambient as [[source_local [target_local related]]].
  destruct base as [base]. destruct arguments as [arguments]. apply sq.
  eapply (type_ind_converted_telescope target_wf base
    (md := arities_decl (recovered_arities_block ar))
    (body := arities_body (arity_body ar.(ar_params) ar.(ar_shape).(cb_indices)
      ar.(ar_body).(Ast.Env.ind_sort) ar.(ar_body).(Ast.Env.ind_name)
      ar.(ar_body).(Ast.Env.ind_kelim) ar.(ar_body).(Ast.Env.ind_relevance)))
    (source_telescope := (params ,,, indices)@[u])); cbn.
  - split; [left; reflexivity|reflexivity].
  - now rw -same_universes.
  - exact source_local.
  - exact target_local.
  - exact related.
  - exact arguments.
Qed.

Lemma recovered_inductive_head_comparison {cf : checker_flags} {Σ : global_env_ext}
    {kn raw params indices u u' Γ args args' pb} (ar : checked_arities (Σ := Σ) kn raw)
    (same_universes : Σ.2 = raw.(Ast.Env.ind_universes))
    (valid : on_udecl_prop Σ.1 Σ.2)
    (consistent : consistent_instance_ext (recovered_arities_environment ar) Σ.2 u)
    (consistent' : consistent_instance_ext (recovered_arities_environment ar) Σ.2 u')
    (instances : cmp_universe_instance (compare_universe (recovered_arities_environment ar) Conv)
      u u')
    (base : ∥ wf_local (recovered_arities_environment ar) Γ ∥)
    (source : wf_local Σ (params ,,, indices))
    (agreement : ∥ conv_ctx Σ
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices)) (params ,,, indices) ∥)
    (arguments : ∥ cumul_ctx_inst (fun Γ t u A =>
      cumulSpec0 typing (recovered_arities_environment ar) Γ Conv t u A) Γ args args'
      (List.rev ((params ,,, indices)@[u])) ∥) :
  ∥ cumulSpec0 typing (recovered_arities_environment ar) Γ pb
      (tInd (mkInd kn 0) u args) (tInd (mkInd kn 0) u' args')
      (tSort ar.(ar_body).(Ast.Env.ind_sort)@[u]) ∥.
Proof.
  pose proof (target_wf := ar.(ar_wf)). destruct target_wf as [target_wf].
  pose proof (ambient := recovered_arities_ambient_agreement ar valid consistent
    base source agreement).
  destruct ambient as [[source_local [target_local related]]].
  destruct base as [base]. destruct arguments as [arguments]. apply sq.
  eapply (cumul_ind_converted_telescope target_wf base
    (md := arities_decl (recovered_arities_block ar))
    (body := arities_body (arity_body ar.(ar_params) ar.(ar_shape).(cb_indices)
      ar.(ar_body).(Ast.Env.ind_sort) ar.(ar_body).(Ast.Env.ind_name)
      ar.(ar_body).(Ast.Env.ind_kelim) ar.(ar_body).(Ast.Env.ind_relevance)))
    (source_telescope := (params ,,, indices)@[u])); cbn.
  - split; [left; reflexivity|reflexivity].
  - now rw -same_universes.
  - now rw -same_universes.
  - exact instances.
  - exact source_local.
  - exact target_local.
  - exact related.
  - exact arguments.
Qed.


(** The recovered telescope certificate supplies the data used by the
    simultaneous environment transport proof. Guard compatibility is the
    separate condition for the kernel's abstract recursive guard. *)
Theorem recovered_arity_typing_conversion {cf : checker_flags} {Σ : global_env_ext}
    {kn raw} (ar : checked_arities (Σ := Σ) kn raw)
    (source : mutual_inductive_body) (body : one_inductive_body)
    (one_body : source.(ind_bodies) = [body])
    (fresh : fresh_global kn Σ.1.(declarations))
    (source_universes : source.(ind_universes) = Σ.2)
    (target_universes : raw.(Ast.Env.ind_universes) = Σ.2)
    (valid : on_udecl_prop Σ.1 Σ.2)
    (source_context : wf_local Σ (source.(ind_params) ,,, body.(ind_indices)))
    (same_sort : body.(ind_sort) = ar.(ar_body).(Ast.Env.ind_sort))
    (agreement : ∥ conv_ctx Σ
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices))
      (source.(ind_params) ,,, body.(ind_indices)) ∥)
    (compatible : arity_guard_compatibility source ar) :
  ∥ (forall Γ t T, typing (arities_env Σ kn source) Γ t T ->
      typing (recovered_arities_environment ar) Γ t T) *
    (forall Γ pb t u A, cumulSpec0 typing (arities_env Σ kn source) Γ pb t u A ->
      cumulSpec0 typing (recovered_arities_environment ar) Γ pb t u A) ∥.
Proof.
  pose proof (target_wf := ar.(ar_wf)). destruct target_wf as [target_wf].
  pose proof (target_context := ar.(ar_shape).(cb_indices_wf)).
  destruct target_context as [target_context]. destruct agreement as [agreement].
  apply sq. eapply (arity_typing_conversion_transport Σ kn source
    (recovered_arities_block ar)); try eassumption.
  - rw one_body. discriminate.
  - discriminate.
  - rw one_body. constructor; [|constructor]. cbn.
    split; [exact same_sort|]. split; [exact source_context|].
    split; [exact target_context|exact agreement].
Qed.

Corollary recovered_arity_typing {cf : checker_flags} {Σ : global_env_ext}
    {kn raw} (ar : checked_arities (Σ := Σ) kn raw)
    (source : mutual_inductive_body) (body : one_inductive_body)
    (one_body : source.(ind_bodies) = [body])
    (fresh : fresh_global kn Σ.1.(declarations))
    (source_universes : source.(ind_universes) = Σ.2)
    (target_universes : raw.(Ast.Env.ind_universes) = Σ.2)
    (valid : on_udecl_prop Σ.1 Σ.2)
    (source_context : wf_local Σ (source.(ind_params) ,,, body.(ind_indices)))
    (same_sort : body.(ind_sort) = ar.(ar_body).(Ast.Env.ind_sort))
    (agreement : ∥ conv_ctx Σ
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices))
      (source.(ind_params) ,,, body.(ind_indices)) ∥)
    (compatible : arity_guard_compatibility source ar)
    {Γ t T} (typed : typing (arities_env Σ kn source) Γ t T) :
  ∥ typing (recovered_arities_environment ar) Γ t T ∥.
Proof.
  pose proof (transport := recovered_arity_typing_conversion ar source body
    one_body fresh source_universes target_universes valid source_context same_sort
    agreement compatible).
  destruct transport as [[types conversions]]. apply sq. exact (types _ _ _ typed).
Qed.


(** Constructor fields are typed in the temporary arity environment. The
    transport theorem therefore recovers their validity in the rebuilt
    environment before any annotation recovery is run. *)
Lemma constructor_fields_environment_transport {cf : checker_flags}
    {Σ : global_env_ext} {Σ' : global_env_ext} {kn m i body indices cd universes}
    (w : wf Σ')
    (transport : forall Γ t T, typing (arities_env Σ kn m) Γ t T -> typing Σ' Γ t T)
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices cd universes) :
  wf_local Σ' (m.(ind_params) ,,, cd.(cstr_args)) *
  ctx_inst (typing Σ') (m.(ind_params) ,,, cd.(cstr_args)) cd.(cstr_indices)
    (List.rev (lift_context #|cd.(cstr_args)| 0 indices)).
Proof.
  split.
  - destruct typed.(on_ctype) as [unused [s [sorted conditions]]].
    pose proof (transport _ _ _ sorted) as recovered.
    rw typed.(cstr_eq) in recovered.
    destruct (it_mkProd_or_LetIn_body (wfΣ := w) _ _ _ _ _ recovered) as [T inner].
    rw app_context_nil_l in inner.
    exact (it_mkProd_or_LetIn_wf_local (wfΣ := w) _ _ _ _ _ inner).
  - eapply ctx_inst_impl; [exact typed.(on_cindices)|].
    intros t A ht. exact (transport _ _ _ (unlift_TermTyp ht)).
Qed.

Corollary recovered_constructor_fields {cf : checker_flags} {Σ : global_env_ext}
    {kn raw} (ar : checked_arities (Σ := Σ) kn raw)
    (source : mutual_inductive_body) (body : one_inductive_body)
    (one_body : source.(ind_bodies) = [body])
    (fresh : fresh_global kn Σ.1.(declarations))
    (source_universes : source.(ind_universes) = Σ.2)
    (target_universes : raw.(Ast.Env.ind_universes) = Σ.2)
    (valid : on_udecl_prop Σ.1 Σ.2)
    (source_context : wf_local Σ (source.(ind_params) ,,, body.(ind_indices)))
    (same_sort : body.(ind_sort) = ar.(ar_body).(Ast.Env.ind_sort))
    (agreement : ∥ conv_ctx Σ
      (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices))
      (source.(ind_params) ,,, body.(ind_indices)) ∥)
    (compatible : arity_guard_compatibility source ar)
    {cd universes}
    (typed : on_constructor (lift_typing typing) Σ kn source 0 body
      body.(ind_indices) cd universes) :
  ∥ wf_local (recovered_arities_environment ar) (source.(ind_params) ,,, cd.(cstr_args)) *
    ctx_inst (typing (recovered_arities_environment ar))
      (source.(ind_params) ,,, cd.(cstr_args)) cd.(cstr_indices)
      (List.rev (lift_context #|cd.(cstr_args)| 0 body.(ind_indices))) ∥.
Proof.
  pose proof (transport := recovered_arity_typing_conversion ar source body
    one_body fresh source_universes target_universes valid source_context same_sort
    agreement compatible).
  destruct transport as [[types conversions]].
  pose proof (target_wf := ar.(ar_wf)). destruct target_wf as [target_wf]. apply sq.
  exact (constructor_fields_environment_transport target_wf types typed).
Qed.
