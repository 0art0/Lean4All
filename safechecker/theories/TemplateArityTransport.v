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

Definition recovered_arities_block {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {kn raw}
    (ar : checked_arities (Σ := Σ) kn raw) :=
  arities_block raw ar.(ar_params)
    [arity_body ar.(ar_params) ar.(ar_shape).(cb_indices) ar.(ar_body).(Ast.Env.ind_sort)
      ar.(ar_body).(Ast.Env.ind_name) ar.(ar_body).(Ast.Env.ind_kelim)
      ar.(ar_body).(Ast.Env.ind_relevance)].

Definition recovered_arities_environment {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {kn raw}
    (ar : checked_arities (Σ := Σ) kn raw) :=
  arities_env Σ kn (recovered_arities_block ar).

(** The abstract guard's existing laws cover exact lookup agreement.
    Rebuilding arity annotations changes those lookups, so transport of the
    guard is a separate compatibility condition. *)
Definition arity_guard_compatibility {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {kn raw} (source : mutual_inductive_body)
    (ar : checked_arities (Σ := Σ) kn raw) : Prop :=
  forall kind Γ ds, guard kind (arities_env Σ kn source) Γ ds ->
    guard kind (recovered_arities_environment ar) Γ ds.

Lemma recovered_arities_context_agreement {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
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


(** The recovered telescope certificate supplies the data used by the
    simultaneous environment transport proof. Guard compatibility is the
    separate condition for the kernel's abstract recursive guard. *)
Theorem recovered_arity_typing_conversion {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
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


(** Constructor fields are typed in the temporary arity environment. The
    transport theorem therefore recovers their validity in the rebuilt
    environment before any annotation recovery is run. *)
Lemma constructor_fields_environment_transport {cf : checker_flags} {gc : GuardChecker}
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

Corollary recovered_constructor_fields {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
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
