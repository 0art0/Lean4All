(* Distributed under the terms of the MIT license. *)
(** Constructor normal forms for the independently checked Boolean family. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatBoolean
  PCUICUnivSubst PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatLiteralShape PCUICNatLiteralInversion PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound
  PCUICNormalComparisonEquivalence PCUICNormalComparisonSteps PCUICNormalInjectivity
  PCUICNormalComparisonInduction.

Import TypingCertificates.
Local Open Scope type_scope.
Section BooleanNormal.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {boolean bmd}
 (view : literal_block_view LiteralBool boolean bmd)
 (found : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).
Let body := literal_body _ _ _ view.
Let boolean_type := literal_nat_type boolean.
Let boolean_form := nfInd (mkInd boolean 0) (normal_instance []) nfNil.

Lemma boolean_type_normal Γ (local : wf_local Σ Γ) :
 deep_type_whnf Σ Γ boolean_type boolean_form Sort.type1.
Proof.
 pose proof (literal_header _ _ _ view) as header.
 destruct header as (_ & _ & params & _ & variance & indices & sorted & _).
 eapply (dn_type_ind Σ Γ (mkInd boolean 0) [] [] bmd body).
 - exact (literal_declared_body _ _ _ view found).
 - unfold ind_var. rewrite variance. destruct ind_movable; reflexivity.
 - exact (arithmetic_boolean_type_typing view found Γ local).
 - unfold body. rewrite sorted. change (normal_sort_eqb Σ Sort.type1 (subst_instance [] Sort.type1) = true).
   replace (subst_instance [] Sort.type1) with Sort.type1 by
     (symmetry; apply closedu_subst_instance_univ; reflexivity).
   apply normal_sort_eqb_refl.
 - unfold ind_telescope. unfold body. rewrite params indices. constructor.
Qed.

Lemma boolean_constructor_normal Γ (local : wf_local Σ Γ) value :
 deep_normal_whnf Σ Γ (arithmetic_boolean boolean value)
   (nfConstruct (mkInd boolean 0) (if value then 1 else 0) (normal_instance []) nfNil)
   boolean_type boolean_form Sort.type1.
Proof.
 pose proof (literal_header _ _ _ view) as header.
 destruct header as (_ & _ & params & _ & variance & _ & _ & _ & _ & projs).
 assert (plain : ind_var (mkInd boolean 0) bmd body = None).
 { unfold ind_var. rewrite variance. destruct ind_movable; reflexivity. }
 assert (nonrecord : eta_record body = false).
 { unfold eta_record, body. rewrite projs (literal_constructors _ _ _ view). reflexivity. }
 assert (normal_type : deep_type Σ Γ boolean_type boolean_form Sort.type1).
 { eapply dn_type_red; [|exact (boolean_type_normal Γ local)].
   eapply dn_red_type.
   - exact (arithmetic_boolean_type_typing view found Γ local).
   - apply dn_red_refl.
   - apply dn_whnf_ind.
   - apply conv_Refl. exact (arithmetic_boolean_type_typing view found Γ local). }
 destruct value.
 - pose proof (literal_declared_next _ _ _ view found) as declared.
   destruct (literal_next_view _ _ _ view) as [args indices].
   eapply (dn_normal_construct Σ Γ (mkInd boolean 0) 1 [] [] bmd body
     (literal_next _ _ _ view) [] [] boolean_form Sort.type1 nfNil boolean_form Sort.type1).
   + exact declared.
   + exact nonrecord.
   + exact plain.
   + exact (arithmetic_boolean_typing view found Γ true local).
   + exact (boolean_type_normal Γ local).
   + unfold cstr_telescope. rewrite params args. constructor.
   + unfold cstr_node_type,cstr_node_indices. rewrite params indices. exact normal_type.
   + apply normal_form_eqb_refl.
   + apply normal_sort_eqb_refl.
 - pose proof (literal_declared_zero _ _ _ view found) as declared.
   destruct (literal_zero_empty _ _ _ view) as [args indices].
   eapply (dn_normal_construct Σ Γ (mkInd boolean 0) 0 [] [] bmd body
     (literal_zero _ _ _ view) [] [] boolean_form Sort.type1 nfNil boolean_form Sort.type1).
   + exact declared.
   + exact nonrecord.
   + exact plain.
   + exact (arithmetic_boolean_typing view found Γ false local).
   + exact (boolean_type_normal Γ local).
   + unfold cstr_telescope. rewrite params args. constructor.
   + unfold cstr_node_type,cstr_node_indices. rewrite params indices. exact normal_type.
   + apply normal_form_eqb_refl.
   + apply normal_sort_eqb_refl.
Qed.

Lemma boolean_conversion_reduction
 (normalizes : DeepNormalizationIn Σ)
 (injective : DeepTypeCtorInjStatement Σ)
 (heads : DeclarativeComparisonInjectivity Σ)
 Γ t value (local : wf_local Σ Γ)
 (typed : typing Σ Γ t boolean_type)
 (converted : convSpec0 typing Σ Γ t (arithmetic_boolean boolean value) boolean_type) :
 ∑ T, deep_red_term Σ Γ t (arithmetic_boolean boolean value) T Sort.type1.
Proof.
 pose proof (arithmetic_boolean_type_typing view found Γ local) as sorted.
 pose proof (arithmetic_boolean_typing view found Γ value local) as ctor_typed.
 destruct (@deep_type_normalization_in cf gc Σ normalizes Γ t boolean_type Sort.type1 typed sorted)
   as [nA [n normal]].
 assert (type_red : deep_red_type Σ Γ boolean_type boolean_type Sort.type1).
 { eapply dn_red_type; [exact sorted|apply dn_red_refl|apply dn_whnf_ind|].
   now apply conv_Refl. }
 assert (ctor_normal : deep_normal Σ Γ (arithmetic_boolean boolean value)
    (nfConstruct (mkInd boolean 0) (if value then 1 else 0) (normal_instance []) nfNil)
    boolean_type boolean_form Sort.type1).
 { eapply dn_normal_red; [exact type_red| |exact (boolean_constructor_normal Γ local value)|reflexivity].
   eapply dn_red_term; [exact sorted|exact ctor_typed|apply dn_red_refl|apply dn_whnf_construct|].
   now apply conv_Refl. }
 pose proof ((certified_normal_comparison_iff_from_injectivity wfΣ normalizes injective heads normal ctor_normal).2 converted) as same.
 destruct n; cbn [normal_form_eqb] in same; try discriminate.
 apply Bool.andb_true_iff in same as [same arguments].
 apply Bool.andb_true_iff in same as [same instance].
 apply Bool.andb_true_iff in same as [owner number].
 apply eqb_eq in owner. apply eqb_eq in number. subst.
 destruct n1; cbn [normal_form_eqb normal_instance] in instance; try discriminate.
 destruct n2; cbn [normal_form_eqb] in arguments; try discriminate.
 pose proof (literal_header _ _ _ view) as header.
 destruct header as (_ & _ & _ & _ & _ & _ & _ & _ & _ & projs).
 assert (nonrecord : eta_record body = false).
 { unfold eta_record, body. rewrite projs (literal_constructors _ _ _ view). reflexivity. }
 destruct value.
 - destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t boolean_type nA Sort.type1
      (mkInd boolean 0) 1 [] nfNil bmd body (literal_next _ _ _ view)
      (literal_declared_next _ _ _ view found) nonrecord normal)
     as [args [md [id [cd [T [reduction [declared [forms typing]]]]]]]].
   destruct args as [|a rest].
   + exists T. exact reduction.
   + destruct (deep_args_cons_inv Σ Γ a rest _ _ forms) as [na [nr [A [nA' [s [ctx [impossible _]]]]]]]. discriminate.
 - destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t boolean_type nA Sort.type1
      (mkInd boolean 0) 0 [] nfNil bmd body (literal_zero _ _ _ view)
      (literal_declared_zero _ _ _ view found) nonrecord normal)
     as [args [md [id [cd [T [reduction [declared [forms typing]]]]]]]].
   destruct args as [|a rest].
   + exists T. exact reduction.
   + destruct (deep_args_cons_inv Σ Γ a rest _ _ forms) as [na [nr [A [nA' [s [ctx [impossible _]]]]]]]. discriminate.
Qed.
End BooleanNormal.
