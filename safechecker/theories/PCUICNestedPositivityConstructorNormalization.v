(* Distributed under the terms of the MIT license. *)
(** Checked constructor telescopes have finite local inspection in both sort
    modes. Leading lets decrease structurally; products use deep type
    normalization. Arbitrary cached let annotations need not themselves be
    syntactic sorts. This does not normalize constructor arguments as terms. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityConstructorShape
 PCUICNestedPositivityTypeNormalization
 PCUICPositivityReduce PCUICPositivityTypedReduction.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Fixpoint nested_constructor_leading_lets t:nat:=
 match t with tLetIn _ _ _ _ body _=>S(nested_constructor_leading_lets body)|_=>0 end.
Lemma nested_constructor_leading_lets_subst ind t values k:
 nested_constructor_telescope ind t ->
 nested_constructor_leading_lets(subst values k t)=nested_constructor_leading_lets t.
Proof. intro shape. induction shape in k|-*;cbn;try reflexivity. now rw IHshape. Qed.
Section Accessibility.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(injectivity:Property1 Σ)(neutral_heads:DeclarativeNeutralInjectivity Σ)
 (normalization:TypingCertificates.DeepNormalizationIn Σ)
 (comparison:PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ).
Theorem nested_constructor_type_accessible ind Γ t T
 (shape:nested_constructor_telescope ind t)(typed:typing Σ Γ t T):
 Acc(nested_type_descent Σ)(Γ,t).
Proof.
 remember(nested_constructor_leading_lets t)as bound eqn:rank.
 revert Γ t T shape typed rank.
 induction bound using lt_wf_ind. intros Γ t T shape typed rank.
 destruct shape.
 - constructor. intros[Δ child]edge. depelim edge.
   exfalso. exact(step_shape Σ Γ _ _ X).
 - eapply nested_sorted_type_accessible;
     try eassumption.
   clear -typed. depind typed;try solve[apply type_Prod;assumption|first[eapply IHtyped|eapply IHtyped1|eapply IHtyped2|eapply IHtyped3];try reflexivity;eassumption|eauto].
 - constructor. intros[Δ child]edge. depelim edge.
   pose proof(let_step_inv _ _ _ _ _ _ _ _ _ X)as next.
   subst child.
   destruct(positivity_step_typing valid injectivity neutral_heads normalization _ _ _ X _ typed)as[child_typed _].
   eapply H;[|eapply nested_constructor_telescope_subst;exact shape|exact child_typed|reflexivity].
   rw(nested_constructor_leading_lets_subst ind B [b] 0 shape). cbn in rank;lia.
Qed.
End Accessibility.
