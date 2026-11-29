(* Distributed under the terms of the MIT license. *)
(** Inference inspects the completed declaration, never the magnitude of the
    literal. A forward request or temporary arity is not a declaration. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatLiteralShape PCUICNatLiteralInversion.
From MetaRocq.Template Require Ast TemplateNatRegistration.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate
 PCUICNatRegistrationBridge PCUICNatLiteralViewBridge TemplateNatLiteralRule.
From Stdlib Require Import ssreflect ssrbool.

Definition template_nat_literal_type (ds : Ast.Env.global_declarations) ind : option Ast.term :=
 if Nat.eqb ind.(inductive_ind) 0 then
 match TemplateNatRegistration.literal_lookup ds ind.(inductive_mind) with
 | Some (Ast.Env.InductiveDecl md) =>
   if template_nat_rule_shapeb md
   then Some (Ast.tInd ind []) else None
 | _ => None
 end else None.

Lemma template_nat_literal_type_sound {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 (hInj : PCUICNormalInjectivity.DeepTypeCtorInjStatement Σ) ds Γ ind value A :
 trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some ds ->
 wf_local Σ Γ -> template_nat_literal_type ds ind = Some A ->
 ∥ (Σ ⨾ Γ ⊢ PCUICAst.tNat ind value : PCUICAst.tInd ind [] []) *
    (trans (PCUICAst.tInd ind [] []) = A) ∥.
Proof.
 intros translated local accepted. destruct ind as [key member].
 unfold template_nat_literal_type in accepted;cbn [inductive_ind inductive_mind] in accepted.
 destruct (Nat.eqb member 0) eqn:index;[|discriminate].
 apply Nat.eqb_eq in index;subst member.
 destruct (TemplateNatRegistration.literal_lookup ds key) as [[constant|raw]|] eqn:found;
   try discriminate.
 destruct (template_nat_rule_shapeb raw) eqn:valid;
   [|discriminate]. injection accepted as <-.
 destruct (literal_lookup_erasure_inverse _ _ _ _ translated found)
   as [decl [lookup erased]].
 destruct decl as [constant|md];cbn [trans_global_decl] in erased;[discriminate|].
 assert (block : trans_minductive_body key md = Some raw).
 { destruct (trans_minductive_body key md);cbn in erased;[|discriminate].
   now injection erased as <-. }
 constructor;split;[|reflexivity].
 eapply type_Nat with (view := literal_rule_view_recover key md raw
   (PCUICNatLiteralViewBridge.literal_recovery_guard_typed wfΣ hNorm hInj key md lookup) block valid);
   first [eassumption|now apply wf_local_c_of_wf_local].
Qed.

Lemma template_native_view_erasure ind value :
 trans (PCUICCumulativitySpec.nat_literal_view ind value) =
 Ast.native_nat_constructor ind value.
Proof.
 unfold PCUICCumulativitySpec.nat_literal_view,Ast.native_nat_constructor.
 destruct NatLit.pred_view;reflexivity.
Qed.

Lemma template_nat_literal_type_complete {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) ds Γ ind value A :
 trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some ds ->
 Σ ⨾ Γ ⊢ PCUICAst.tNat ind value : A ->
 template_nat_literal_type ds ind = Some (Ast.tInd ind []).
Proof.
 intros translated typed.
 destruct (literal_typed_metadata _ _ _ _ typed) as [md [[view found] member]].
 destruct (literal_lookup_erasure _ _ _ _ translated found) as [rd [lookup converted]].
 cbn [trans_global_decl] in converted.
 destruct (trans_minductive_body ind.(inductive_mind) md) as [raw|] eqn:erased;
 cbn in converted;try discriminate converted.
 injection converted as <-.
 unfold template_nat_literal_type. rw member. cbn [Nat.eqb]. rw lookup.
 rw (literal_rule_view_erases _ _ _ view erased). reflexivity.
Qed.
