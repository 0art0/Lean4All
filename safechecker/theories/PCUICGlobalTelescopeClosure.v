(* Distributed under the terms of the MIT license. *)
(** Global head telescopes introduce no variables from a local context. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICConversionBoundary
  PCUICClosed PCUICUnivSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma declared_inductive_telescope_closed {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) ind md id u (declared : declared_inductive Σ ind md id) :
  closed_ctx (ind_telescope md id u).
Proof.
  unfold ind_telescope. rw closedn_subst_instance_context.
  exact (closed_wf_local (Σ := (Σ.1, md.(ind_universes))) w (conv_boundary_ind_telescope_decl (wfΣ := w) declared)).
Qed.

Lemma declared_constructor_telescope_closed {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) ind k md id cd u (declared : declared_constructor Σ (ind, k) md id cd) :
  closed_ctx (cstr_telescope ind md cd u).
Proof.
  unfold cstr_telescope. rw -subst_instance_app_ctx closedn_subst_instance_context.
  exact (closed_wf_local (Σ := (Σ.1, md.(ind_universes))) w (conv_boundary_cstr_telescope_decl (wfΣ := w) declared)).
Qed.
