(* Distributed under the terms of the MIT license. *)
(** Raising the concluding sort of two arity arguments gives a positive
    erased-join witness whenever their eta bodies are related by a chain. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICAnnotatedCumulTyping PCUICConversionBoundary
  PCUICConversionChain PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICProductChains PCUICChainCollapse PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionElChains TemplateConversionSimulations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module EC := PCUICSafeConversionElChains.

Section ArityJoin.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma movable_final_arity_raise_conversion Γ na a a' k k' D D' f g K
 (typedL : typing Σ Γ f (tProd na a (Sort.super k) D (tSort k)))
 (typedR : typing Σ Γ g (tProd na a' (Sort.super k') D' (tSort k')))
 (domains : Chain Σ Γ D D')
 (upper : wf_sort Σ K)
 (belowL : leq_sort (global_ext_constraints Σ) k K)
 (belowR : leq_sort (global_ext_constraints Σ) k' K)
 (bodies : EC.arity_body (Σ := Σ) Γ na a (Sort.super k) D (tSort k)
    na a' (Sort.super k') D' (tSort k') f g) :
 convSpec0 typing Σ Γ
   (tUpA (tProd na a (Sort.super k) D (tSort k)) K f)
   (tUpA (tProd na a' (Sort.super k') D' (tSort k')) K g)
   (tProd na a (Sort.super K) D (tSort K)).
Proof.
 destruct (annotated_typing_boundary typedL) as [sP sortedL].
 destruct (annotated_typing_boundary typedR) as [sP' sortedR].
 destruct (inversion_tProd sortedL) as [domainL codomainL].
 destruct (inversion_tProd sortedR) as [domainR codomainR].
 pose proof (wfL := vass_s_wf domainL).
 pose proof (wfR := vass_s_wf domainR).
 pose proof (sortL := type_Sort Σ _ K wfL upper).
 pose proof (sortR := type_Sort Σ _ K wfR upper).
 pose proof (productL := type_Prod Σ Γ na _ _ _ _ domainL sortL).
 pose proof (productR := type_Prod Σ Γ na _ _ _ _ domainR sortR).
 assert (raisedL : typing Σ Γ
   (tUpA (tProd na a (Sort.super k) D (tSort k)) K f)
   (tProd na a (Sort.super K) D (tSort K))).
 { eapply type_UpA; [exact typedL|exact sortedL|reflexivity| |exact upper|exact belowL|exact productL].
   cbn [arity_relevant]. destruct k; reflexivity. }
 assert (raisedR : typing Σ Γ
   (tUpA (tProd na a' (Sort.super k') D' (tSort k')) K g)
   (tProd na a' (Sort.super K) D' (tSort K))).
 { eapply type_UpA; [exact typedR|exact sortedR|reflexivity| |exact upper|exact belowR|exact productR].
   cbn [arity_relevant]. destruct k'; reflexivity. }
 (* A chain of domains also relates the final product types. Thus the right
    witness can be used at the left product without adding domain lifts. *)
 pose proof (products := prod_dom_chain_of wfΣ hNorm hInj upper domains _ _ domainL (vass_s_sorted domainR)).
 pose proof (back := chain_sym products).
 pose proof (raisedRL := type_chain_with_sortings back (chain_target_sortings_of wfΣ back) _ raisedR).
 pose proof (etaL := normal_eta_body_typing wfΣ Γ na a (Sort.super k) D (tSort k) f codomainL typedL).
 pose proof (etaR := normal_eta_body_typing wfΣ Γ na a' (Sort.super k') D' (tSort k') g codomainR typedR).
 pose proof (etaRL := normal_swap_typing wfΣ (Θ := []) wfL domains etaR).
 cbn in etaL, etaRL.
 destruct (EC.chain_upper_conversion wfΣ hNorm hInj hComparison bodies etaL etaRL)
   as [_ converted].
 pose proof (body := converted K upper belowL belowR).
 eapply conv_η_fun; [exact domainL|exact sortL|exact raisedL|exact raisedRL|].
 pose proof (variable := type_Rel Σ _ 0 (vass na a D) wfL eq_refl).
 cbn in variable.
 pose proof (closed := typing_closed_context variable).
 pose proof (weakL := weakening Σ Γ [vass na a D] _ _ wfΣ wfL raisedL).
 pose proof (weakR := weakening Σ Γ [vass na a D] _ _ wfΣ wfL raisedRL).
 cbn in weakL, weakR.
 pose proof (sortWeak := weakening_typing (wfΣ := wfΣ) (Γ := Γ)
   (Γ' := [vass na a D]) (Γ'' := [vass na a D]) wfL sortL).
 cbn in sortWeak.
 pose proof (domainWeak := (All_local_env_tip (typing_wf_local sortWeak)).2).
 pose proof (betaL := conv_upA_beta typing Σ _ na a (Sort.super K) _ (tSort K)
   na a (Sort.super k) _ (tSort k) k K (lift0 1 f) (tRel 0)
   domainWeak sortWeak variable eq_refl weakL (conv_typing wfΣ _ _ _ _ body).1).
 (* The beta rule keeps the right witness's stored annotations while its
    application is typed at the left product. *)
 pose proof (betaR := conv_upA_beta typing Σ _ na a (Sort.super K) _ (tSort K)
   na a' (Sort.super k') _ (tSort k') k' K (lift0 1 g) (tRel 0)
   domainWeak sortWeak variable eq_refl weakR (conv_typing wfΣ _ _ _ _ body).2).
 cbn in betaL, betaR |- *.
 eapply conv_Trans; [exact closed|exact betaL|].
 eapply conv_Trans; [exact closed|exact body|].
 apply conv_Sym. exact betaR.
Qed.

Lemma movable_final_arity_raise_join Γ na a a' k k' D D' f g K
 (typedL : typing Σ Γ f (tProd na a (Sort.super k) D (tSort k)))
 (typedR : typing Σ Γ g (tProd na a' (Sort.super k') D' (tSort k')))
 (domains : Chain Σ Γ D D')
 (upper : wf_sort Σ K)
 (belowL : leq_sort (global_ext_constraints Σ) k K)
 (belowR : leq_sort (global_ext_constraints Σ) k' K)
 (bodies : EC.arity_body (Σ := Σ) Γ na a (Sort.super k) D (tSort k)
    na a' (Sort.super k') D' (tSort k') f g) :
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ
   (tUpA (tProd na a (Sort.super k) D (tSort k)) K f)
   (tUpA (tProd na a' (Sort.super k') D' (tSort k')) K g).
Proof.
 pose proof (converted := movable_final_arity_raise_conversion Γ na a a' k k' D D' f g K
   typedL typedR domains upper belowL belowR bodies).
 intros A B left right. apply sq.
 exists (tUpA (tProd na a' (Sort.super k') D' (tSort k')) K g),
   (tUpA (tProd na a' (Sort.super k') D' (tSort k')) K g).
 split; [exact (conversion_retype wfΣ converted left)|].
 split; [exact (conv_Refl typing Σ Γ _ _ right)|reflexivity].
Qed.
End ArityJoin.
