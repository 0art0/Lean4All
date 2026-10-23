(* Distributed under the terms of the MIT license. *)
(** Typing predicate for cache-head reducers. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICAnnotatedSpine PCUICConversionBoundary
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICWfUniverses PCUICCtxInst PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity
  PCUICComputationalNormalComparison.
From MetaRocq.SafeChecker Require Import TemplateBidirectional PCUICCaseParameters.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section CacheArguments.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

(** The pass runs on terms that have SOME type. The type is never computed
    here: the hypothesis only justifies the reducer's termination. *)
Definition typed_term Γ t : Prop := ∥ ∑ T, typing Σ Γ t T ∥.

End CacheArguments.
