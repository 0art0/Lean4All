(* Distributed under the terms of the MIT license. *)
(** Sound finite equality and surface-reduction probes on established inputs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionSpine
 TemplateConversionReduction TemplateConversionErasureCoherence TemplateSyntaxEquality
 TemplateConversionPartial PCUICConversionCongruence.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The nonrecursive prefix of [template_partial_shortcut]. *)
Definition template_partial_probe (x y : Ast.term) : bool :=
 if eqb_template_term x y then true else
 match template_surface_step x, template_surface_step y with
 | Some x', Some y' =>
     eqb_template_term x' y || eqb_template_term x y' || eqb_template_term x' y'
 | Some x', None => eqb_template_term x' y
 | None, Some y' => eqb_template_term x y'
 | None, None => false
 end.

Lemma template_partial_probe_accepts x y (accepted : template_partial_probe x y = true) :
 template_partial_shortcut x y = true.
Proof.
 unfold template_partial_probe in accepted.
 destruct x; cbn [template_partial_shortcut]; fold template_partial_shortcut;
 destruct (eqb_template_term _ _) eqn:same; try reflexivity;
 now rw accepted.
Qed.

Section Soundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma template_erasure_reducts_coherent Γ t u a b A B
 (left : cumulSpec0 typing Σ Γ Conv t a A)
 (right : cumulSpec0 typing Σ Γ Conv u b B)
 (same : trans a = trans b) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (template_erasure_structural_coherence wfΣ hInj hNorm a b Γ same A B
   (cumul_typing wfΣ _ Conv _ _ _ left).2
   (cumul_typing wfΣ _ Conv _ _ _ right).2) as [middle].
 pose proof (back := conversion_retype wfΣ (cumul_Sym typing Σ Γ Conv _ _ _ right)
   (cumul_typing wfΣ _ Conv _ _ _ middle).2).
 apply sq. eapply cumul_Trans.
 - exact (typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ left).1).
 - exact left.
 - eapply cumul_Trans; [|exact middle|exact back].
   exact (typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ left).1).
Qed.

Theorem template_partial_probe_sound Γ t u
 (accepted : template_partial_probe (trans t) (trans u) = true) :
 template_heterogeneous_conversion Σ Γ t u.
Proof.
 intros A B left right. unfold template_partial_probe in accepted.
 destruct (eqb_template_term (trans t) (trans u)) eqn:same.
 - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same.
   exact (template_erasure_structural_coherence wfΣ hInj hNorm t u Γ same A B left right).
 - destruct (template_surface_step (trans t)) as [x|] eqn:left_step;
     destruct (template_surface_step (trans u)) as [y|] eqn:right_step; try discriminate accepted.
   + destruct (template_surface_step_sound wfΣ hInj left left_step) as [a [erasedL stepL]].
     destruct (template_surface_step_sound wfΣ hInj right right_step) as [b [erasedR stepR]].
     apply orb_true_iff in accepted as [one|both].
     * apply orb_true_iff in one as [onlyL|onlyR].
       -- apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in onlyL.
          eapply template_erasure_reducts_coherent; [exact stepL|apply cumul_Refl; exact right|].
          now rw erasedL.
       -- apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in onlyR.
          eapply template_erasure_reducts_coherent; [apply cumul_Refl; exact left|exact stepR|].
          now rw erasedR.
     * apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in both.
       eapply template_erasure_reducts_coherent; [exact stepL|exact stepR|].
       now rw erasedL erasedR.
   + destruct (template_surface_step_sound wfΣ hInj left left_step) as [a [erasedL stepL]].
     apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in accepted.
     eapply template_erasure_reducts_coherent; [exact stepL|apply cumul_Refl; exact right|].
     now rw erasedL.
   + destruct (template_surface_step_sound wfΣ hInj right right_step) as [b [erasedR stepR]].
     apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in accepted.
     eapply template_erasure_reducts_coherent; [apply cumul_Refl; exact left|exact stepR|].
     now rw erasedR.
Qed.
End Soundness.
