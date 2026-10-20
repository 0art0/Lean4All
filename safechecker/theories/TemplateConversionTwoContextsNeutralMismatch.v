(* Distributed under the terms of the MIT license. *)
(** Different supported neutral shapes reject without inspecting children. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionTwoContextsNeutralAgreement PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_split_neutral_tag (t : term) : option nat :=
 match t with
 | tRel _ => Some 0 | tConst _ _ => Some 1 | tApp _ _ _ _ _ _ _ => Some 2
 | tCase _ _ _ _ => Some 3 | tProj _ _ _ _ _ => Some 4
 | tFix _ _ => Some 5 | tCoFix _ _ => Some 6 | _ => None
 end.
Definition template_split_neutral_shape_mismatch (t u : term) : bool :=
 match template_split_neutral_tag t, template_split_neutral_tag u with
 | Some i, Some j => negb (Nat.eqb i j) | _, _ => false
 end.

Lemma template_split_neutral_shape_agreement {cf : checker_flags} {Σ : global_env_ext} Γ t u
 (agreement : declarative_neutral_agree Σ Γ t u) :
 template_split_neutral_shape_mismatch t u = false.
Proof. destruct agreement; reflexivity. Qed.

Definition template_split_neutral_metadata_mismatch (t u : term) : bool :=
 match t, u with
 | tCase ci _ _ _, tCase cj _ _ _ => negb (eqb ci cj)
 | tFix _ i, tFix _ j | tCoFix _ i, tCoFix _ j => negb (Nat.eqb i j)
 | _, _ => template_split_neutral_shape_mismatch t u
 end.

Lemma template_split_neutral_metadata_agreement {cf : checker_flags} {Σ : global_env_ext} Γ t u
 (agreement : declarative_neutral_agree Σ Γ t u) :
 template_split_neutral_metadata_mismatch t u = false.
Proof.
 destruct agreement; cbn [template_split_neutral_metadata_mismatch];
   try reflexivity; now rw ?ReflectEq.eqb_refl ?Nat.eqb_refl.
Qed.

Theorem template_split_neutral_metadata_rejection {cf : checker_flags} {Σ : global_env_ext}
 declarations Γ Δ t u
 (shortcut : template_partial_shortcut (trans t) (trans u) = false)
 (mismatch : template_split_neutral_metadata_mismatch t u = true) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 intro contexts. exists false. split.
 - apply (orec_returns_graph _ (split_neutral _ _ _ _)).
   change (orec_returns (TemplateSplit.step declarations (template_constraint_universes Σ))
     (TemplateSplit.neutral_step declarations (template_constraint_universes Σ)
       (trans_local Γ) (trans_local Δ) (trans t) (trans u)) (Some false)).
   unfold TemplateSplit.neutral_step. rw shortcut.
   destruct t; destruct u; try discriminate mismatch;
   cbn [trans];
   repeat match goal with
   | |- context [Ast.mkApps (trans ?f) [_]] => destruct (trans f)
   end;
   try (apply Bool.negb_true_iff in mismatch; rw mismatch); constructor.
 - split; [discriminate|]. intros rejected [agreement].
   pose proof (same := template_split_neutral_metadata_agreement _ _ _ agreement).
   rw mismatch in same. discriminate.
Qed.
