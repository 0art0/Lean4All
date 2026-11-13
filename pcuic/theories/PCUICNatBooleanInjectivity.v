(* Distributed under the terms of the MIT license. *)
(** Boolean result comparison follows from the existing finite constructor
    observers; it adds no constructor-injectivity assumption. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICNatBoolean PCUICNatLiteralShape PCUICNatLiteralTyping PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComparisonSteps PCUICConstructorObserver.
Import TypingCertificates.
Section BooleanInjectivity.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
 (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
 {boolean bmd} (view : literal_block_view LiteralBool boolean bmd)
 (found : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Theorem arithmetic_boolean_injective Γ left right T :
 convSpec0 typing Σ Γ (arithmetic_boolean boolean left) (arithmetic_boolean boolean right) T -> left = right.
Proof.
 pose proof (literal_declared_zero _ _ _ view found) as zero.
 pose proof (literal_declared_next _ _ _ view found) as next.
 destruct (literal_header _ _ _ view)
  as (finite & pars & params & free & variance & indices & sort & relevant & complete & projections).
 assert (fin : isCoFinite bmd.(ind_finite) = false).
 { destruct bmd.(ind_finite);cbn;congruence. }
 assert (eta : eta_record (literal_body _ _ _ view) = false).
 { unfold eta_record. now rewrite (literal_constructors _ _ _ view). }
 assert (allowed : is_allowed_ind_elimination
   (literal_body _ _ _ view).(ind_kelim) (Sort.super observer_tag_sort)).
 { pose proof (declared_type_constructor_elimination wfΣ zero ltac:(now rewrite sort)) as elimination.
   now rewrite elimination. }
 destruct left,right;intros converted;try reflexivity;unfold arithmetic_boolean in converted.
 - pose proof (parameterized_constructor_tags_equal_with_lets
    (wfΣ := wfΣ) injective normalizes next relevant fin eta allowed converted) as impossible.
   discriminate impossible.
 - pose proof (parameterized_constructor_tags_equal_with_lets
    (wfΣ := wfΣ) injective normalizes zero relevant fin eta allowed converted) as impossible.
   discriminate impossible.
Qed.
End BooleanInjectivity.
