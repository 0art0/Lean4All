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

Lemma constructor_context_sorts {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) Γ Δ us
    (typed : sorts_local_ctx (lift_typing typing) Σ Γ Δ us) :
  assumption_sorts Δ = us.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih] in us, typed |- *; cbn in *.
  - destruct us; [reflexivity|contradiction].
  - exact (ih _ typed.1).
  - destruct us as [|u us]; [contradiction|].
    destruct typed as [tail [_ [equal]]]. now rw (ih _ tail) equal.
Qed.

Lemma source_constructor_sorts {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
    kn m i body indices cds us
    (typed : All2 (on_constructor (lift_typing typing) Σ kn m i body indices) cds us) :
  map (fun cd => assumption_sorts cd.(cstr_args)) cds = us.
Proof.
  induction typed as [|cd universes cds us constructor tail ih]; cbn; [reflexivity|].
  now rw (constructor_context_sorts _ _ _ _ constructor.(on_cargs)) ih.
Qed.
