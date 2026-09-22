(* Distributed under the terms of the MIT license. *)
(** Independent unfolding and substitution results, together with the
    remaining retyping wrappers that require conversion endpoint typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICOpenStatementsCore PCUICValidityFull PCUICIotaTyping PCUICCumulTypingCore
  PCUICSubstitution PCUICValidity PCUICFixTyping PCUICTypeJoin.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalSound PCUICNormalSpine
  PCUICNormalRecord PCUICCoFixTyping PCUICCoFixCaseTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.

Set Default Goal Selector "!".

Section DeepTyping.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.
Context (boundary : CumulTypingStatement Σ).

(** Endpoint typing is an open obligation, separate from unary normalization.
    Property 1 concerns already-typed weak-head normal types and does not
    supply the endpoint typings used by these wrappers. *)
Lemma deep_conv_typing_at {Γ pb t u A s} :
  typing Σ Γ A (tSort s) -> cumulSpec0 typing Σ Γ pb t u A ->
  typing Σ Γ t A * typing Σ Γ u A.
Proof using boundary. intros _ hc. exact (boundary _ _ _ _ _ hc). Qed.

Lemma deep_cumulSpec0_sorting Γ pb t u A :
  cumulSpec0 typing Σ Γ pb t u A -> ∑ s, typing Σ Γ A (tSort s).
Proof using wfΣ boundary.
  intro hc. exact (validity_sort_full (boundary _ _ _ _ _ hc).1).
Qed.

Theorem deep_cumulSpec0_typing Γ pb t u A :
  cumulSpec0 typing Σ Γ pb t u A -> typing Σ Γ t A * typing Σ Γ u A.
Proof using boundary. exact (boundary Γ pb t u A). Qed.

Lemma deep_conv_right_typing {Γ t u A} :
  typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u A -> typing Σ Γ u A.
Proof using boundary. intros _ hc. exact (boundary _ _ _ _ _ hc).2. Qed.

(* [deep_fix_rhs] was a re-export of [PCUICFixTyping.fix_rhs_typing] under
   the name of an open obligation.  Fix unfolding is a theorem and nothing
   assumed it, so the wrapper is gone and clients use the theorem. *)

(** Unlike the former wrapper through [boundary], this theorem can be
    used to construct endpoint typing itself. *)
Lemma deep_cofix_case_rhs (hIndLF : ind_telescope_let_free Σ) :
  CoFixCaseRhsStatement Σ.
Proof using wfΣ norm.
  exact (cofix_case_rhs_typing hIndLF).
Qed.

Lemma deep_cofix_proj_rhs
    (hIndLF : ind_telescope_let_free Σ) (hCtorLF : PCUICAlgoConvCompleteness.ctor_args_let_free Σ) :
  forall Γ p mfix idx args narg fn T,
  Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix idx) args) : T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  Σ ;;; Γ |- tProj p (mkApps fn args) : T.
Proof using wfΣ norm.
  exact (cofix_proj_rhs_typing
    (deep_ctor_param_telescope (ind_params_let_free_of_telescope hIndLF))
    (deep_record_proj_telescope hIndLF hCtorLF)
    (deep_ind_params_subslet (Σ := Σ))).
Qed.

(* [deep_conv_subst_proj] was this same application under the name of an
   open obligation.  Its clients now take [IndParamsStatement] and apply
   [conv_subst_proj_of_ind_params] themselves, so the wrapper is gone. *)

End DeepTyping.
