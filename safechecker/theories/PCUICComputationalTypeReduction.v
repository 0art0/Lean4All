(* Distributed under the terms of the MIT license. *)
(** * Computational certificates for neutral evaluation *)
From MetaRocq.Utils Require Import utils.
From Equations.Prop Require Import DepElim.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.SafeChecker Require Import PCUICNormalization
  PCUICNormalizationCompleteness

  PCUICSafeConversionView TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool Eqdep_dec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TypeReduction.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ).

Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Lemma computational_type_before_reduction Γ A A' s n
    (red : deep_red_type Σ Γ A A' s) (normal : deep_type Σ Γ A' n s) :
  deep_type Σ Γ A n s.
Proof.
  destruct (type_head Γ A' n s normal) as [B [next endpoint]].
  depelim red. depelim next.
  apply (dn_type_red Σ Γ A B n s); [|exact endpoint].
  apply dn_red_type; [|exact next2].
  exact (PCUICDeepNormalDeterminism.whred_trans red1 next1).
Defined.

End TypeReduction.
