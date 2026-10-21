(* Distributed under the terms of the MIT license. *)
(** Every retained neutral has a supported outer shape. Application spines
    have either an ordinary head or a fixpoint head. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionPartialOrder TemplateConversionNeutralProgress TemplateConversionTwoContextsApplications
 TemplateConversionTwoContextsOrdinarySpines TemplateConversionTwoContextsRecursiveSpines
 TemplateConversionTwoContextsFixAgreement TemplateConversionTwoContextsNeutralMismatch
 TemplateConversionTwoContextsAppliedMismatch TemplateConversionTwoContextsMixedTypes
 TemplateConversionTwoContextsCaseScrutinees TemplateConversionTwoContextsCases
 TemplateConversionTwoContextsNeutralAgreement.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_simple_neutrals (t u : term) : bool :=
 match template_split_atomic_neutral_tag t, template_split_atomic_neutral_tag u with
 | Some _, Some _ => true | _, _ => false end.

Lemma template_split_application_families t u
 (appliedL : isApp t = true) (appliedR : isApp u = true)
 (sourceL : template_source_neutral_type_head t)
 (sourceR : template_source_neutral_type_head u) :
 template_split_applied_head_mismatch t u = true \/
 template_split_applied_fixpoints t u = true \/ template_split_ordinary_applications t u = true.
Proof.
 unfold template_source_neutral_type_head, head in sourceL, sourceR.
 unfold template_split_applied_head_mismatch, template_split_applied_fixpoints,
   template_split_ordinary_applications, head.
 rw appliedL appliedR. cbn [andb].
 destruct (decompose_app t) as [h args] eqn:left_shape.
 destruct (decompose_app u) as [k bs] eqn:right_shape.
 pose proof (decompose_app_nonnil t h args appliedL left_shape) as nonemptyL.
 pose proof (decompose_app_nonnil u k bs appliedR right_shape) as nonemptyR.
 destruct args as [|a args]; [contradiction|]. destruct bs as [|b bs]; [contradiction|].
 cbn [fst] in sourceL, sourceR |- *.
 destruct h; try contradiction sourceL; destruct k; try contradiction sourceR.
 all: try solve [right; right; reflexivity | right; left; reflexivity].
 all: left; reflexivity.
Qed.

Definition template_split_neutral_outer_shape (t : term) : Prop :=
 match t with
 | tRel _ | tConst _ _ | tApp _ _ _ _ _ _ _ | tCase _ _ _ _
 | tProj _ _ _ _ _ | tFix _ _ => True
 | _ => False end.

Lemma template_split_source_neutral_outer t
 (source : template_source_neutral_type_head t) : template_split_neutral_outer_shape t.
Proof. destruct t; exact I || contradiction source. Qed.

Theorem template_split_retained_neutrals_covered {cf : checker_flags} {Σ : global_env_ext}
 Γ Δ t u evidence
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence) :
 template_split_neutral_metadata_mismatch t u = true \/
 template_split_applied_head_mismatch t u = true \/
 template_split_bare_fixpoints t u = true \/ template_split_case_heads t u = true \/
 template_split_applied_fixpoints t u = true \/
 template_split_simple_neutrals t u = true \/ template_split_ordinary_applications t u = true.
Proof.
 destruct represented as [[n [m [A [B [s [r [left [right forest]]]]]]]] syntax].
 destruct (template_split_retained_neutral_stop _ left) as [stoppedL _].
 destruct (template_split_retained_neutral_stop _ right) as [stoppedR _].
 pose proof (template_certified_source_neutral_head _ _ stoppedL) as sourceL.
 pose proof (template_certified_source_neutral_head _ _ stoppedR) as sourceR.
 pose proof (template_split_source_neutral_outer _ sourceL) as outerL.
 pose proof (template_split_source_neutral_outer _ sourceR) as outerR.
 destruct (template_split_neutral_metadata_mismatch t u) eqn:metadata; [now left|right].
 destruct t; try contradiction outerL; destruct u; try contradiction outerR.
 all: try discriminate metadata.
 all: try solve [repeat first [left; reflexivity | right]].
 destruct (template_split_application_families (tApp na sA sB t1 t2 t3 t4)
   (tApp na0 sA0 sB0 u1 u2 u3 u4) eq_refl eq_refl sourceL sourceR)
   as [mixed|[recursive|ordinary]].
 - now left.
 - right; right; right; now left.
 - right; right; right; right; now right.
Qed.
