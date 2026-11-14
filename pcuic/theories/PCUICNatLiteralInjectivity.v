(* Distributed under the terms of the MIT license. *)
(** Binary literal comparison justified by ordinary constructor observers. *)
From Equations.Prop Require Import DepElim.
From Stdlib Require Import NArith ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatLiteralShape
 PCUICNatLiteralTyping PCUICNatLiteralInversion PCUICNatRegistration PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComparisonSteps PCUICConstructorObserver.

Lemma literal_view_of_nat ind n :
 nat_literal_view ind (NatLit.of_N (N.of_nat n)) =
 match n with
 | 0 => tConstruct ind 0 [] []
 | S n => tConstruct ind 1 [] [tNat ind (NatLit.of_N (N.of_nat n))]
 end.
Proof.
 destruct n; [unfold nat_literal_view; now rewrite NatLit.pred_view_zero|].
 rewrite Nat2N.inj_succ.
 change (nat_literal_view ind (NatLit.succ (NatLit.of_N (N.of_nat n))) =
   tConstruct ind 1 [] [tNat ind (NatLit.of_N (N.of_nat n))]).
 unfold nat_literal_view. now rewrite NatLit.pred_view_succ.
Qed.

Import TypingCertificates.
Section Injectivity.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
 (heads : DeclarativeNeutralInjectivity Σ).

Lemma literal_views_convert Γ ind left right T :
 convSpec0 typing Σ Γ (tNat ind left) (tNat ind right) T ->
 convSpec0 typing Σ Γ (nat_literal_view ind left) (nat_literal_view ind right) T.
Proof.
 intro converted. destruct (conv_typing wfΣ _ _ _ _ converted) as [hl hr].
 eapply conv_Trans; [exact (typing_closed_context hl)| |].
 - apply conv_Sym. apply conv_nat_view; [exact hl|].
   exact (literal_native_view_typing wfΣ hl).
 - eapply conv_Trans; [exact (typing_closed_context hl)|exact converted|].
   apply conv_nat_view; [exact hr|]. exact (literal_native_view_typing wfΣ hr).
Qed.

Lemma literal_numerals_injective Γ key md (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)) :
 forall n m T,
 convSpec0 typing Σ Γ
  (tNat (mkInd key 0) (NatLit.of_N (N.of_nat n)))
  (tNat (mkInd key 0) (NatLit.of_N (N.of_nat m))) T -> n = m.
Proof.
 pose proof (literal_rule_declared_zero _ _ view found) as zero.
 pose proof (literal_rule_declared_next _ _ view found) as next.
 destruct (literal_rule_header _ _ view)
   as (finite & pars & params & free & variance & indices & sort & relevant & complete & projections).
 assert (fin : isCoFinite md.(ind_finite) = false).
 { destruct md.(ind_finite); cbn; congruence. }
 assert (eta : eta_record (literal_rule_body _ _ view) = false).
 { unfold eta_record. now rewrite (literal_rule_constructors _ _ view). }
 assert (plain : ind_var (mkInd key 0) md (literal_rule_body _ _ view) = None).
 { unfold ind_var. rewrite variance. destruct ind_movable; reflexivity. }
 assert (allowed : is_allowed_ind_elimination
   (literal_rule_body _ _ view).(ind_kelim) (Sort.super observer_tag_sort)).
 { pose proof (declared_type_constructor_elimination wfΣ zero
    ltac:(now rewrite sort)) as elim. now rewrite elim. }
 induction n as [|n ih]; intros [|m] T converted; [reflexivity| | |].
 - pose proof (literal_views_convert _ _ _ _ _ converted) as observed.
   rewrite !literal_view_of_nat in observed.
   pose proof (parameterized_constructor_tags_equal_with_lets
     (wfΣ := wfΣ) injective normalizes zero relevant fin eta allowed observed) as impossible.
   discriminate impossible.
 - pose proof (literal_views_convert _ _ _ _ _ converted) as observed.
   rewrite !literal_view_of_nat in observed.
   pose proof (parameterized_constructor_tags_equal_with_lets
     (wfΣ := wfΣ) injective normalizes next relevant fin eta allowed observed) as impossible.
   discriminate impossible.
 - pose proof (literal_views_convert _ _ _ _ _ converted) as observed.
   rewrite !literal_view_of_nat in observed.
   pose proof (parameterized_constructor_arguments_convert_with_lets
     wfΣ normalizes injective heads next relevant fin eta plain allowed observed) as arguments.
   depelim arguments.
   match goal with compared : sigT _ |- _ =>
    destruct compared as [U compared]; f_equal; exact (ih m U compared)
   end.
Qed.

Theorem literal_conversion_injective Γ ind left right T :
 convSpec0 typing Σ Γ (tNat ind left) (tNat ind right) T -> left = right.
Proof.
 intro converted. pose proof (conv_typing wfΣ _ _ _ _ converted).1 as typed.
 destruct (literal_typed_metadata _ _ _ _ typed) as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 pose proof (literal_numerals_injective Γ key md view found
   (N.to_nat (NatLit.to_N left)) (N.to_nat (NatLit.to_N right)) T) as same.
 rw !N2Nat.id !NatLit.of_N_to_N in same.
 specialize (same converted). apply NatLit.to_N_inj.
 now apply N2Nat.inj in same.
Qed.
Lemma literal_not_a_sort Γ ind value s :
 typing Σ Γ (tNat ind value) (tSort s) -> False.
Proof.
 intro typed.
 destruct (literal_typed_metadata _ _ _ _ typed) as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 assert (principal : typing Σ Γ (tNat (mkInd key 0) value) (tInd (mkInd key 0) [] [])).
 { eapply type_Nat with (view := view); [exact (typing_wf_local typed)|exact found]. }
 destruct (annotated_typing_boundary typed) as [s' sorted].
 destruct (comparison_assigned_inductive_head wfΣ normalizes injective typed principal
   sorted (dn_whnf_sort Σ Γ s)) as [u [args impossible]].
 discriminate impossible.
Qed.
Lemma literal_not_a_product Γ ind value na sa sb domain codomain :
 typing Σ Γ (tNat ind value) (tProd na sa sb domain codomain) -> False.
Proof.
 intro typed.
 destruct (literal_typed_metadata _ _ _ _ typed) as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 assert (principal : typing Σ Γ (tNat (mkInd key 0) value) (tInd (mkInd key 0) [] [])).
 { eapply type_Nat with (view := view); [exact (typing_wf_local typed)|exact found]. }
 destruct (annotated_typing_boundary typed) as [s' sorted].
 destruct (comparison_assigned_inductive_head wfΣ normalizes injective typed principal
   sorted (dn_whnf_prod Σ Γ na sa sb domain codomain)) as [u [args impossible]].
 discriminate impossible.
Qed.
End Injectivity.
