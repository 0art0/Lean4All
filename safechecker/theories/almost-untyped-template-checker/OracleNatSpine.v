From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses
  PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICComputationalNormalSound PCUICNormalForms PCUICComputationalNormalComparison.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations TemplateConversionSplitNeutrals TemplateConversionTwoContexts.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionFoundations.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedRelevance
  UntypedConversionSoundness UntypedRecordSoundness UntypedNeutralSoundness UntypedCaseSoundness
  UntypedSpineNormal.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require TemplateConversionSplitTypes TemplateConversionVerdicts.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICChainCollapse PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICProductChains.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICQuotReductRetyping PCUICErasureNormalDeterminism.
From MetaRocq.PCUIC Require PCUICLiftTower.
Import TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSyntactic.
From MetaRocq.PCUIC.Conversion Require PCUICTowerNormal PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.

From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfAtoms OracleWhnfApp.
From MetaRocq.PCUIC Require Import PCUICNatLiteralSyntax PCUICNatArithmetic.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise.

(** * The typed source of a binary operation applied to two arguments

    docs/nat-whnf-rule.md, section 9.8. A typed term whose translation is an
    atom applied to two arguments, the atom having only sources of a binary
    function type into an inductive type, has typed sources for both
    arguments and a type chain related to the result type. Lifts erased by
    the translation cannot sit in such a spine: a lifted term is a type and
    an arity lift acts on a function into a sort. *)

Section Spine.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Definition binary_result (key result : kername) := literal_nat_type result.
Definition binary_unary (key result : kername) :=
 tProd arithmetic_binder Sort.type1 Sort.type1 (literal_nat_type key) (literal_nat_type result).
Definition binary_function (key result : kername) :=
 tProd arithmetic_binder Sort.type1 Sort.type1 (literal_nat_type key) (binary_unary key result).

Definition binary_spine_at (key result : kername) Γ (T : term) (l : list Ast.term) : Type :=
 match l with
 | [] => PCUICConversionChain.Chain Σ Γ T (binary_function key result)
 | [a] => (∑ a0, (Σ ⨾ Γ ⊢ a0 : literal_nat_type key) × (trans a0 = a)) ×
     PCUICConversionChain.Chain Σ Γ T (binary_unary key result)
 | [a; b] => (∑ a0 b0, (Σ ⨾ Γ ⊢ a0 : literal_nat_type key) × (trans a0 = a) ×
     (Σ ⨾ Γ ⊢ b0 : literal_nat_type key) × (trans b0 = b)) ×
     PCUICConversionChain.Chain Σ Γ T (literal_nat_type result)
 | _ => True
 end.

Lemma binary_spine key result Γ f : Ast.isApp f = false ->
 match f with Ast.tInd _ _ | Ast.tConstruct _ _ _ => False | _ => True end ->
 (forall h T, match h with tUp _ _ _ | tUpA _ _ _ | tApp _ _ _ _ _ _ _ => False | _ => True end ->
   Σ ⨾ Γ ⊢ h : T -> trans h = f ->
   PCUICConversionChain.Chain Σ Γ T (binary_function key result)) ->
 forall t l T, Σ ⨾ Γ ⊢ t : T -> trans t = Ast.mkApps f l -> ∥ binary_spine_at key result Γ T l ∥.
Proof.
 intros atom plain head.
 induction t; intros sp TT typed e;
 lazymatch type of typed with
 | _ ⨾ _ ⊢ tUp _ _ _ : _ =>
   destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner [ws' ls]];
   destruct (IHt sp _ inner e) as [ih];
   pose proof (wfΓ := typing_wf_local inner);
   pose proof (ws := typing_wf_sort wfΣ inner)
 | _ ⨾ _ ⊢ tUpA _ _ _ : _ =>
   destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na0 & sA0 & sB0 & A0 & B0 & s0 & sT & sU & eP & hg & hP & hc & ws' & ls & hU);
   match goal with IH : forall l T, _ ⨾ _ ⊢ ?g : T -> _, hg : _ ⨾ _ ⊢ ?g : _ |- _ =>
     destruct (IH sp _ hg e) as [ih] end
 | _ ⨾ _ ⊢ tApp _ _ _ _ _ _ _ : _ =>
   cbn [trans] in e;
   destruct (mkApps_last_inv _ _ _ _ (trans_not_empty_app _) atom e) as [l' [-> e']];
   destruct (PCUICAlphaAdmissible.inversion_tApp typed) as [hj [hB [hf ha]]];
   match goal with IH : forall l T, _ ⨾ _ ⊢ ?g : T -> _, hf : _ ⨾ _ ⊢ ?g : _ |- _ =>
     destruct (IH l' _ hf e') as [ih] end;
   pose proof (unique := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typed
     (type_App _ _ _ _ _ _ _ _ _ hj hB hf ha));
   destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [r hp]
 | _ =>
   destruct sp as [|x0 sp]; [constructor; refine (head _ _ _ typed e); exact I|];
   exfalso; rewrite (atom_mkApps f (x0 :: sp) atom ltac:(discriminate)) in e; trans_shape e
 end.
 (* inductive and constructor atoms *)
 all: try (destruct args as [|a0 args]; [discriminate e|]; cbn in e; injection e as ef e1 e2; subst f; exact plain).
 - (* a lifted type *)
   destruct sp as [|a [|b [|c sp]]]; cbn in ih; [exfalso|exfalso|exfalso|constructor; exact I].
   + eapply PCUICArityRaise.chain_prod_sort_absurd;
       [..|exact (PCUICConversionChain.chain_sym ih)]; eassumption.
   + eapply PCUICArityRaise.chain_prod_sort_absurd;
       [..|exact (PCUICConversionChain.chain_sym ih.2)]; eassumption.
   + exact (TemplateConversionSimulation.chain_sort_inductive_absurd wfΣ hInj hNorm wfΓ ws ih.2).
 - (* an application *)
   destruct l' as [|a [|b l']]; cbn in ih |- *; constructor.
   + destruct (PCUICChainCollapse.chain_product_collapse wfΣ hNorm hInj hp ih) as [chA hcod].
     split.
     * eexists. split; [exact (PCUICChainCollapse.chain_retype wfΣ chA ha)|reflexivity].
     * exact (PCUICConversionChain.chain_trans unique (hcod _ ha)).
   + destruct ih as [[a0 [ta ea]] ch].
     destruct (PCUICChainCollapse.chain_product_collapse wfΣ hNorm hInj hp ch) as [chA hcod].
     split.
     * exists a0. eexists. repeat split; [exact ta|exact ea|exact (PCUICChainCollapse.chain_retype wfΣ chA ha)].
     * exact (PCUICConversionChain.chain_trans unique (hcod _ ha)).
   + destruct l'; exact I.
 - (* an arity lift *)
   subst. pose proof (hB := PCUICTelescopeWf.inversion_Prod_codom hP).
   destruct sp as [|a [|b [|c sp]]]; cbn in ih; [exfalso|exfalso|exfalso|constructor; exact I].
   + pose proof (cod := PCUICChainCollapse.chain_product_codomains wfΣ hNorm hInj hP ih).
     destruct B0; try discriminate hc.
     * eapply PCUICArityRaise.chain_prod_sort_absurd;
         [..|exact (PCUICConversionChain.chain_sym cod)]; try eassumption;
         [exact (typing_wf_local hB)|exact (PCUICWfUniverses.typing_sort_wf wfΣ hB)].
     * cbn in hc.
       pose proof (cod2 := PCUICChainCollapse.chain_product_codomains wfΣ hNorm hInj hB cod).
       eapply TemplateConversionSimulation.arity_not_inductive;
         [..|exact cod2]; try eassumption.
       exact (PCUICTelescopeWf.inversion_Prod_codom hB).
   + pose proof (cod := PCUICChainCollapse.chain_product_codomains wfΣ hNorm hInj hP ih.2).
     eapply TemplateConversionSimulation.arity_not_inductive; [..|exact cod]; eassumption.
   + exact (PCUICChainCollapse.chain_prod_ind_absurd wfΣ hNorm hInj hP ih.2).
Qed.

(** A typed source of a constant at a binary function type is the constant:
    the lifts the translation erases cannot be typed there. *)
Lemma binary_const key result Γ kn u f :
 Σ ⨾ Γ ⊢ f : binary_function key result -> trans f = Ast.tConst kn u -> f = tConst kn u.
Proof.
 intros typed e.
 destruct (PCUICAnnotatedTypingUnique.typing_head_chain typed) as [H [head ch]].
 destruct f; try (trans_shape e);
 lazymatch goal with
 | |- tUp _ _ _ = _ => idtac
 | |- tUpA _ _ _ = _ => idtac
 | |- _ => cbn in e; injection e as -> ->; reflexivity
 end.
 - (* a lifted type *)
   exfalso. destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner [ws' ls]].
   inversion head; subst.
   exact (PCUICArityRaise.chain_prod_sort_absurd wfΣ hNorm hInj (typing_wf_local typed) ws'
     (PCUICConversionChain.chain_sym ch)).
 - (* an arity lift *)
   exfalso. destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na0 & sA0 & sB0 & A0 & B0 & s0 & sT & sU & eP & hg & hP & hc & ws' & ls & hU).
   inversion head; subst. cbn [arity_up] in ch, hU.
   pose proof (hB := PCUICTelescopeWf.inversion_Prod_codom hU).
   pose proof (cod := PCUICChainCollapse.chain_product_codomains wfΣ hNorm hInj hU ch).
   destruct B0; try discriminate hc; cbn [arity_up] in cod, hB.
   + exact (PCUICArityRaise.chain_prod_sort_absurd wfΣ hNorm hInj (typing_wf_local hB) ws'
       (PCUICConversionChain.chain_sym cod)).
   + pose proof (cod2 := PCUICChainCollapse.chain_product_codomains wfΣ hNorm hInj hB cod).
     eapply TemplateConversionSimulation.arity_not_inductive;
       [..|exact cod2]; try eassumption.
     * exact (PCUICTelescopeWf.inversion_Prod_codom hB).
     * apply TemplateConversionSimulation.arity_concl_arity_up.
Qed.

End Spine.
