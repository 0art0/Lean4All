(* Distributed under the terms of the MIT license. *)
(** Negative binary comparison is a consequence of typed constructor
    injectivity, not an assumption about extracted arithmetic. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICConversionBoundary
 PCUICNatLiteralInjectivity PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.

Definition template_native_disjoint (left right : Ast.term) : bool :=
 match left, right with
 | Ast.tNat ind a, Ast.tNat ind' b =>
   ReflectEq.eqb ind ind' && negb (NatLit.eqb a b)
 | _, _ => false
 end.

Lemma template_native_disjoint_spec left right :
 template_native_disjoint left right = true ->
 exists ind a b, left = Ast.tNat ind a /\ right = Ast.tNat ind b /\ a <> b.
Proof.
 destruct left; cbn [template_native_disjoint]; try discriminate.
 destruct right; cbn [template_native_disjoint]; try discriminate.
 rw andb_true_iff. intros [family different].
 apply ReflectEq.eqb_eq in family; subst.
 eexists _, _, _. split; [reflexivity|]. split; [reflexivity|].
 intro same. apply NatLit.eqb_eq in same. rw same in different. discriminate.
Qed.

Lemma native_application_not_literal head args ind value :
 args <> [] -> Ast.mkApps head args <> Ast.tNat ind value.
Proof. destruct args; [contradiction|]. destruct head; discriminate. Qed.

Import TypingCertificates.
Section Comparison.
Context {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
 (heads : DeclarativeNeutralInjectivity Σ).

(** A lift erased to literal syntax would have a literal as its code;
    actual typing rules this out. *)
Lemma typed_native_erasure : forall source Γ A,
 typing Σ Γ source A -> forall ind value,
 trans source = Ast.tNat ind value -> source = tNat ind value.
Proof.
 fix recurse 1. intros source Γ A typed ind' value' erased.
 destruct source; cbn [trans] in erased; try discriminate erased.
 all: try solve [match type of erased with
 | Ast.mkApps ?head ?args = Ast.tNat ?i ?v =>
   exfalso; exact (native_application_not_literal head args i v ltac:(discriminate) erased)
 end].
 all: try solve [destruct args; cbn [Ast.mkApps] in erased; discriminate erased].
 - destruct (inversion_tUp typed) as [inner rest].
   pose proof (recurse _ _ _ inner _ _ erased) as same.
   rewrite same in inner. exfalso.
   exact (literal_not_a_sort wfΣ normalizes injective _ _ _ _ inner).
 - destruct prim as [kind model]; destruct model;
   cbn [trans_prim] in erased; discriminate erased.
 - destruct (PCUICAlphaAdmissible.inversion_tUpA typed)
     as (na & sA & sB & B & C & s1 & sT & sU & shape & inner & rest).
   pose proof (recurse _ _ _ inner _ _ erased) as same.
   rewrite same in inner. rewrite shape in inner. exfalso.
   eapply (literal_not_a_product wfΣ normalizes injective); exact inner.
 - now injection erased as -> ->.
Qed.

Lemma template_native_disjoint_code_false Γ left right s :
 typing Σ Γ left (tSort s) -> template_native_disjoint (trans left) (trans right) = false.
Proof.
 intro typed. destruct (template_native_disjoint (trans left) (trans right)) eqn:binary; [|reflexivity].
 exfalso. destruct (template_native_disjoint_spec _ _ binary) as [ind [a [b [el rest]]]].
 pose proof (typed_native_erasure _ _ _ typed _ _ el) as same.
 rewrite same in typed. exact (literal_not_a_sort wfΣ normalizes injective _ _ _ _ typed).
Qed.

Lemma template_native_disjoint_function_false Γ left right na sa sb domain codomain :
 typing Σ Γ left (tProd na sa sb domain codomain) ->
 template_native_disjoint (trans left) (trans right) = false.
Proof.
 intro typed. destruct (template_native_disjoint (trans left) (trans right)) eqn:binary; [|reflexivity].
 exfalso. destruct (template_native_disjoint_spec _ _ binary) as [ind [a [b [el rest]]]].
 pose proof (typed_native_erasure _ _ _ typed _ _ el) as same.
 rewrite same in typed. exact (literal_not_a_product wfΣ normalizes injective _ _ _ _ _ _ _ _ typed).
Qed.

Theorem template_native_disjoint_not_convertible Γ left right A :
 typing Σ Γ left A -> typing Σ Γ right A ->
 template_native_disjoint (trans left) (trans right) = true ->
 convSpec0 typing Σ Γ left right A -> False.
Proof.
 intros typedL typedR disjoint converted.
 destruct (template_native_disjoint_spec _ _ disjoint) as [ind [a [b [el [er different]]]]].
 pose proof (typed_native_erasure _ _ _ typedL _ _ el) as ->.
 pose proof (typed_native_erasure _ _ _ typedR _ _ er) as ->.
 apply different. exact (literal_conversion_injective wfΣ normalizes injective heads _ _ _ _ _ converted).
Qed.
End Comparison.
