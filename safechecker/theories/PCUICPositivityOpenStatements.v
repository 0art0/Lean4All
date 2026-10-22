(* Distributed under the terms of the MIT license. *)
(** * Open statements about positivity, before annotation recovery

    Positivity reads a constructor's argument types after reduction
    ([pos_arg_red]). Statements that the development needs about it and
    does not prove are collected here, as named definitions that consumers
    take as section hypotheses. [TemplatePositivityOpenStatements] holds the
    ones stated in terms of recovery, and exports this file, so the census
    is in one place.

    Each statement records its kind: a REDUCTION is genuinely open but
    strictly smaller than what it serves; a PLACEHOLDER is the served goal
    restricted to a case, and reduces nothing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation PCUICCacheArguments.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Assumption types may mention the recursive block. Only bodies that the
    evaluator can unfold must be free of it. *)
Definition context_bodies_absent (kn : kername) (Γ : context) :=
  forall n d b, nth_error Γ n = Some d -> d.(decl_body) = Some b -> no_ind_occ kn b.

(** PLACEHOLDER, the reduction case of
    [PCUICCacheAbsence.reduce_cache_argument_positive_argument]. An argument
    that is positive only because it REDUCES to a positive type may have its
    children rewritten by the cache pass, for instance the argument of a beta
    redex, before positivity reduction gets to contract it. That the
    rewritten term still reduces to a positive type is a confluence property
    of positivity reduction against the cache pass's typed head reductions,
    which the annotated syntax does not prove. *)
Definition CacheChildrenReducedPositivityStatement {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}
    (Σ : global_env_ext) (kn : kername) (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
    (reduce : forall Γ t, typed_term (Σ := Σ) Γ t -> {u : term & PCUICDeepNormal.whred Σ Γ t u}) :=
  forall depth md Γ u (hu : typed_term (Σ := Σ) Γ u) T ty',
    typing Σ Γ u T -> context_bodies_absent kn Γ ->
    positivity_reduction Σ Γ u ty' -> positive_cstr_arg Σ kn md Γ ty' ->
    positive_cstr_arg Σ kn md Γ
      (map_cache_children wfΣ (reduce_cache_argument wfΣ hInj reduce depth) Γ u hu).
