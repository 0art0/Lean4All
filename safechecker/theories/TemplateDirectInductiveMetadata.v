(* Distributed under the terms of the MIT license. *)
(** Recover pending-body premises from checked arities, only in proofs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubst PCUICTelescopeWf
  PCUICWeakeningEnv PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveAssembly TemplateConstructorCheckingCompleteness TemplateIndCheck.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record direct_pending_body_metadata {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md i body := {
  pending_body_formed : on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body);
  pending_body_declared : declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body);
  pending_body_instance : consistent_instance_ext (arities_env Σ kn md) md.(ind_universes) (abstract_ind_instance md);
  pending_params_identity : md.(ind_params)@[abstract_ind_instance md] = md.(ind_params);
  pending_indices_identity : body.(ind_indices)@[abstract_ind_instance md] = body.(ind_indices);
  pending_sort_identity : body.(ind_sort)@[abstract_ind_instance md] = body.(ind_sort);
  pending_params_typed : wf_local (arities_env Σ kn md) md.(ind_params);
  pending_indices_typed : wf_local (arities_env Σ kn md) (md.(ind_params) ,,, body.(ind_indices))
}.

Lemma direct_pending_metadata {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) kn md
    (wfΣ : wf Σ) (wfAr : wf (arities_env Σ kn md)) (own : md.(ind_universes) = Σ.2)
    i body (found : nth_error md.(ind_bodies) i = Some body) :
  ∥ direct_pending_body_metadata Σ kn md i body ∥.
Proof.
  pose proof (formed := direct_arities_formation Σ kn md own wfAr).
  pose proof (bodies := onInductives formed).
  assert (selected : nth_error (arities_decl md).(ind_bodies) i = Some (arities_body body)).
  { cbn. now rw nth_error_map found. }
  pose proof (valid := Alli_nth_error _ _ _ _ _ _ bodies selected).
  destruct (onArity valid) as [_ [s [typed _]]].
  rw (ind_arity_eq valid) in typed. cbn [arities_decl arities_body ind_params ind_indices ind_sort] in typed.
  destruct (it_mkProd_or_LetIn_body md.(ind_params) _ _ _ _ typed) as [T indicesTyped].
  rw app_context_nil_l in indicesTyped.
  pose proof (context := it_mkProd_or_LetIn_wf_local body.(ind_indices) _ _ _ _ indicesTyped).
  destruct (it_mkProd_or_LetIn_body body.(ind_indices) _ _ _ _ indicesTyped) as [U sortTyped].
  pose proof (sortValid := typing_sort_wf wfΣ sortTyped).
  pose proof (extended := weakening_env_wf_local Σ _ context _ wfAr (extends_add_global_decl _ _)).
  assert (universes : on_udecl_prop Σ.1 Σ.2).
  { rw -own. apply (weaken_lookup_on_global_env' (arities_env Σ kn md).1 kn (InductiveDecl (arities_decl md)) wfAr).
    cbn. now rw eqb_refl. }
  destruct (abstract_arities_metadata wfAr found (eq_sym own) universes extended sortValid)
    as [declared [consistent [parameters [indices sort]]]].
  apply sq. refine {| pending_body_formed := valid; pending_body_declared := declared;
    pending_body_instance := consistent; pending_params_identity := parameters;
    pending_indices_identity := indices; pending_sort_identity := sort;
    pending_params_typed := (All_local_env_app_inv extended).1;
    pending_indices_typed := extended |}.
Qed.
