(* Distributed under the terms of the MIT license. *)
(** The two-context checker on the nodes of a movable block.

    Two nodes of a block whose instances agree up to the irrelevant
    universes are compared argument by argument against [args_chain]: the
    arguments of the right node are not typed in the telescope of the left
    node, so the walk reads each entry at its own two types (TO_REVIEW
    notes 159, 160.10 and 162). *)
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralComparison.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCases PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICErasureSimulation PCUICWfUniverses PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC.Conversion Require PCUICErasureNormalDeterminism PCUICNormalSound PCUICTowerNormal PCUICConstructorObserver PCUICComputationalNormalSound PCUICFieldRetyping.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICConversionChain PCUICGlobalEnv PCUICContextSubst.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require PCUICCertifiedNormalComputation TemplateConversionVerdicts TemplateConversionSimulations.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial TemplateConversionOrigins TemplateConversionPrincipalReaders TemplateConversionPartialProofs TemplateConversionAgreements TemplateConversionFoundations PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence PCUICSafeConversionNodeWalk TemplateConversionTwoContexts TemplateConversionSplitNeutrals TemplateConversionEnvironmentModel PCUICConstructorComparison.
From MetaRocq.Utils Require PartialFixpoint.
From Partial Require Partial PFix.
From Equations Require Equations.
From Stdlib Require ssreflect Lia.

Module TemplateConversionTwoContextsMovableEntries.
Arguments existT {A P}.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCases PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICCtxInst.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPrincipalReaders.TemplateConversionContextualJoint TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionAgreements.TemplateConversionPositive TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitNeutrals.TemplateConversionTwoContextsBlocks TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionSplitNeutrals.TemplateConversionTwoContextsFunctions TemplateConversionSplitNeutrals.TemplateConversionShortcutSoundness TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness TemplateConversionAgreements.TemplateConversionGlobalPositive TemplateConversionSplitNeutrals.TemplateConversionTwoContextsDeclaredArguments TemplateConversionSplitNeutrals.TemplateConversionTwoContextsGlobalHeads TemplateConversionSplitNeutrals.TemplateConversionTwoContextsTelescopes TemplateConversionEnvironmentModel PartialFixpoint.
Import Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module B := TemplateBasicAst.
Module NW := PCUICSafeConversionNodeWalk.
Local Notation uc := PCUICEraseAnnotations.up_core.

(** The translation erases the lifts, so it reads a tower at its core. *)
Ltac nonproof_relevant h e :=
  eexists; split; [exact h|constructor; clear -e;
    lazymatch type of e with Universes.Sort.is_sprop ?s = false => destruct s; first [reflexivity|discriminate e] end].

Lemma trans_up_core T : trans T = trans (uc T).
Proof. induction T; try reflexivity. exact IHT. Qed.

(** The assigned sorts of two types do not matter to their comparison
    (the statement of [template_split_compare_assigned_sorts], which comes
    later in the development). *)
Section MovableSorts.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_movable_head_sort_result Γ s result
 (computed : exec (TemplateSplit.head Γ (Ast.tSort s)) result) :
 result = Some (Ast.tSort s).
Proof.
 pose proof (called := template_split_call_inv declarations universes
   (split_local (request_whnf Γ (Ast.tSort s))) result computed).
 exact (graph_functional body _ _ _ called
   (template_backend_whnf_sort declarations universes Γ s)).
Qed.

Lemma template_movable_compare_assigned_sorts Γ S s Δ R r t u result S' R'
 (computed : graph body (split_compare Γ (Ast.tSort S) s Δ (Ast.tSort R) r t u) result) :
 graph body (split_compare Γ (Ast.tSort S') s Δ (Ast.tSort R') r t u) result.
Proof.
 apply orec_graph_returns in computed. TemplateConversionSplitNeutrals.template_backend_unfold_in backend computed.
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort S) s
   Δ (Ast.tSort R) r t u) result) in computed.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)); try template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort S') s
   Δ (Ast.tSort R') r t u) result).
 unfold TemplateSplit.compare_step in computed |- *.
 destruct (template_partial_shortcut t u); [exact computed|].
 destruct (Sort.is_sprop s && Sort.is_sprop r); [exact computed|].
 destruct (template_native_disjoint t u); [exact computed|].
 destruct (template_split_bind_inv declarations universes _ _ _ computed)
   as [[failed _]|[left [left_run rest]]].
 - discriminate (template_movable_head_sort_result Γ S None failed).
 - pose proof (same := template_movable_head_sort_result Γ S _ left_run). injection same as ->.
   eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
   destruct (template_split_bind_inv declarations universes _ _ _ rest)
     as [[failed _]|[right [right_run tail]]].
   + discriminate (template_movable_head_sort_result Δ R None failed).
   + pose proof (same := template_movable_head_sort_result Δ R _ right_run). injection same as ->.
     eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
     exact tail.
Qed.
End MovableSorts.

Section Entries.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations)
 (evidence : template_partial_evidence (Σ := Σ)).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation exec := (orec_returns body).
Local Abbreviation csize c := (certified_derivation_size _ c).

Variable earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt (template_task_forest (task_head Γ t query),
     template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))).

Variable earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child.

(** Two values at the same sorts, by certificates that read them as values
    of sorts: the type comparison of the checker decides their Chain. *)
Lemma template_split_sort_values_agreement Γ Δ a a' l l' nh nA ns nh' nA' ns'
 (left : C.deep_normal Σ Γ a nh (tSort l) nA ns) (right : C.deep_normal Σ Δ a' nh' (tSort l') nA' ns')
 (nonproofL : Sort.is_sprop ns = false) (nonproofR : Sort.is_sprop ns' = false)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (smaller : csize left + csize right < comparison_forest_size evidence.1) :
 exists answer, graph body
   (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) (trans a) (trans a')) (Some answer) /\
   (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ a a' ∥).
Proof.
 pose (child := template_contextual_types wfΣ Γ Δ a a' l l'
   (sq (C.deep_normal_soundness Σ _ _ _ _ _ _ left))
   (sq (C.deep_normal_soundness Σ _ _ _ _ _ _ right)) contexts).
 pose (forest := [pack_comparison_certificate left; pack_comparison_certificate right]).
 assert (selected : template_partial_represents (partial_comparison (simulation_types child)) (forest, 0)).
 { split; [|reflexivity].
   exists (pack_comparison_certificate left), (pack_comparison_certificate right).
   split; [reflexivity|]. split.
   - left. exists ns, nh, nA, left. split; [|reflexivity]. rw nonproofL. now destruct l.
   - left. exists ns', nh', nA', right. split; [|reflexivity]. rw nonproofR. now destruct l'. }
 assert (lower : template_partial_evidence_lt (forest, 0) evidence).
 { left. change (csize left + (csize right + 0) < comparison_forest_size evidence.1). lia. }
 exact (earlier_types child (forest, 0) selected lower).
Qed.


(** The parts of a certificate of a value: the head of its type, its own
    head, and the same certificate read at the head of the type. *)
Lemma template_split_normal_parts Γ t n A nA s (normal : C.deep_normal Σ Γ t n A nA s)
 (nonproof : Sort.is_sprop s = false) :
 exists A' (query : template_head_task (Σ := Σ) Γ t) (residual : C.deep_normal Σ Γ t n A' nA s),
   ∥ C.whred Σ Γ A A' ∥ /\ ∥ C.whnf Σ Γ A' ∥ /\
   ∥ typing Σ Γ A' (tSort s) × convSpec0 typing Σ Γ A A' (tSort s) ∥ /\
   ∥ convSpec0 typing Σ Γ t query.(head_task_end) A' ∥ /\
   template_head_task_size query < csize normal /\ csize residual <= csize normal.
Proof.
 unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
 depelim normal1. depelim normal2.
 pose (target := (conv_typing wfΣ _ _ _ _ c).2).
 exists A', {| head_task_end := t'; head_task_red := normal2_1; head_task_stop := normal2_2 |}.
 exists (C.dn_normal_red Σ Γ t t' A' A' n nA s
    (C.dn_red_type Σ Γ A' A' s target (C.dn_red_refl Σ Γ A') normal1_2
       (conv_Refl typing Σ Γ A' (tSort s) target))
    (C.dn_red_term Σ Γ t t' A' s t2 t3 normal2_1 normal2_2 c0) normal3 e).
 split; [exact (sq normal1_1)|]. split; [exact (sq normal1_2)|].
 split; [exact (sq (target, c))|]. split; [exact (sq c0)|].
 pose proof (positive := certified_derivation_size_positive _ normal1_1).
 unfold template_head_task_size. cbn [head_task_red head_task_stop].
 split.
 - change (csize normal2_1 + csize normal2_2 <
     S (S (csize normal1_1 + csize normal1_2) + S (csize normal2_1 + csize normal2_2) + csize normal3)). lia.
 - change (S (S (1 + csize normal1_2) + S (csize normal2_1 + csize normal2_2) + csize normal3) <=
     S (S (csize normal1_1 + csize normal1_2) + S (csize normal2_1 + csize normal2_2) + csize normal3)). lia.
Qed.

(** A sort entry: the two arguments are values of towers over sorts, and
    the type comparison of the checker decides their Chain. *)
Lemma template_split_sort_entry_agreement Γ Δ a a' T T' U U' l l' nh nA nh' nA'
 (left : C.deep_normal Σ Γ a nh T nA U) (right : C.deep_normal Σ Δ a' nh' T' nA' U')
 (sortedL : ∥ typing Σ Γ T (tSort U) ∥) (sortedR : ∥ typing Σ Δ T' (tSort U') ∥)
 (eL : uc T = tSort l) (eR : uc T' = tSort l')
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (smaller : csize left + csize right < comparison_forest_size evidence.1) :
 exists answer, graph body
   (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) (trans a) (trans a')) (Some answer) /\
   (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ a a' ∥).
Proof.
 destruct sortedL as [sortedL], sortedR as [sortedR].
 pose proof (npL := PCUICTowerNormal.tower_sort_not_sprop wfΣ hNorm hInj _ _ _ _ sortedL eL).
 pose proof (npR := PCUICTowerNormal.tower_sort_not_sprop wfΣ hNorm hInj _ _ _ _ sortedR eR).
 destruct (retained_tower_sort_residual (sq wfΣ) (sq hInj) (sq hNorm) _ _ _ _ _ _ _ _ left (le_n _) npL eL)
   as [nAL [nsL [resL [nonproofL boundL]]]].
 destruct (retained_tower_sort_residual (sq wfΣ) (sq hInj) (sq hNorm) _ _ _ _ _ _ _ _ right (le_n _) npR eR)
   as [nAR [nsR [resR [nonproofR boundR]]]].
 apply (template_split_sort_values_agreement Γ Δ a a' l l' _ _ _ _ _ _ resL resR nonproofL nonproofR contexts).
 change (comparison_certificate_size (pack_comparison_certificate resL) <= csize left) in boundL.
 change (comparison_certificate_size (pack_comparison_certificate resR) <= csize right) in boundR.
 change (comparison_certificate_size (pack_comparison_certificate resL) +
   comparison_certificate_size (pack_comparison_certificate resR) < comparison_forest_size evidence.1). lia.
Qed.


(** One side of an arity entry: the product the tower of the entry type
    reduces to, the head of the argument, and a certificate that reads the
    eta body of that head as a value of the sort of the codomain. *)
Lemma template_split_arity_side Γ a T U na sA sB D C l nh nA
 (normal : C.deep_normal Σ Γ a nh T nA U)
 (sorted : ∥ typing Σ Γ T (tSort U) ∥)
 (eT : uc T = tProd na sA sB D C) (eC : uc C = tSort l)
 (nonproof : Sort.is_sprop U = false) :
 exists sBW CW (query : template_head_task (Σ := Σ) Γ a) nf nB ns
   (cert : C.deep_normal Σ (Γ ,, vass na sA D)
     (tApp na sA sBW (lift0 1 D) (lift 1 1 CW) (lift0 1 query.(head_task_end)) (tRel 0)) nf (tSort l) nB ns),
   uc CW = tSort l /\ Sort.is_sprop ns = false /\
   ∥ typing Σ Γ (tProd na sA sBW D CW) (tSort U) × convSpec0 typing Σ Γ T (tProd na sA sBW D CW) (tSort U) ∥ /\
   ∥ convSpec0 typing Σ Γ a query.(head_task_end) (tProd na sA sBW D CW) ∥ /\
   template_head_task_size query < csize normal /\ csize cert < csize normal.
Proof.
 destruct (template_split_normal_parts Γ a nh T nA U normal nonproof)
   as [W [query [residual [[red] [[stop] [[[typedW convW]] [[convF] [smallQ smallR]]]]]]]].
 destruct (PCUICTowerNormal.tower_prod_red Γ T W na sA sB D C red eT) as [sBW [CW [eW eCW]]].
 pose proof (shape := PCUICTowerNormal.tower_prod_whnf W Γ na sA sBW D CW stop eW). subst W.
 destruct (retained_function_body (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   Γ a query.(head_task_end) na sA sBW D CW U nh nA residual nonproof
   (sq query.(head_task_red)) (sq query.(head_task_stop))) as [nf [nB [bodyc lower]]].
 destruct (eta_codomain (sq wfΣ) (sq typedW)) as [codomain].
 assert (eCW' : uc CW = tSort l) by (rw eCW; exact eC).
 pose proof (np := PCUICTowerNormal.tower_sort_not_sprop wfΣ hNorm hInj _ _ _ _ codomain eCW').
 destruct (retained_tower_sort_residual (sq wfΣ) (sq hInj) (sq hNorm) _ _ _ _ _ _ _ _ bodyc (le_n _) np eCW')
   as [nB' [ns [cert [nonproof' bound]]]].
 exists sBW, CW, query, nf, nB', ns, cert.
 split; [exact eCW'|]. split; [exact nonproof'|]. split; [exact (sq (typedW, convW))|].
 split; [exact (sq convF)|]. split; [exact smallQ|].
 unfold comparison_certificate_lt in lower.
 change (comparison_certificate_size (pack_comparison_certificate bodyc) < csize residual) in lower.
 change (csize cert <= comparison_certificate_size (pack_comparison_certificate bodyc)) in bound. lia.
Qed.

(** Two types with equal erasures are Chain related (the statement of
    [erased_type_chain] of the shortcut module, which comes later). *)
Lemma movable_erased_type_chain {Γ X Y sX sY} :
 PCUICEraseAnnotations.erase_annotations X = PCUICEraseAnnotations.erase_annotations Y ->
 Σ ;;; Γ |- X : tSort sX -> Σ ;;; Γ |- Y : tSort sY -> PCUICConversionChain.Chain Σ Γ X Y.
Proof.
 intros erased tX tY.
 pose proof (hSX := type_Sort Σ Γ sX (typing_wf_local tX) (PCUICWfUniverses.typing_wf_sort wfΣ tX)).
 pose proof (hSY := type_Sort Σ Γ sY (typing_wf_local tY) (PCUICWfUniverses.typing_wf_sort wfΣ tY)).
 destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ hNorm Γ X (tSort sX) (Sort.super sX) tX hSX) as [mX [nX dX]].
 destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ hNorm Γ Y (tSort sY) (Sort.super sY) tY hSY) as [mY [nY dY]].
 pose proof (cX := PCUICCertifiedNormalComputation.certified_deep_derivation_computation wfΣ hNorm hInj hHeads hComparison
   (TypingCertificates.nj_type Γ X nX sX) (PCUICNormalComplete.deep_normal_sort_type wfΣ dX)).
 pose proof (cY := PCUICCertifiedNormalComputation.certified_deep_derivation_computation wfΣ hNorm hInj hHeads hComparison
   (TypingCertificates.nj_type Γ Y nY sY) (PCUICNormalComplete.deep_normal_sort_type wfΣ dY)).
 cbn in cX, cY.
 pose proof (mv := (PCUICNormalSound.normal_ctx_move_refl (typing_wf_local tX), eq_refl)
   : PCUICErasureNormalDeterminism.erasure_move (Σ := Σ) Γ Γ).
 pose proof (el := PCUICErasureNormalDeterminism.erasure_normal_determinism wfΣ hNorm hInj hComparison _ cX
   Γ Y nY sY sX sY mv erased tX tY (inl cY)).
 exact (PCUICErasureNormalDeterminism.computational_type_el_chain wfΣ hNorm hInj hComparison mv.1 tX tY cX cY el).
Qed.

(** The eta bodies of two arguments of an arity entry, read at the core
    products of the entry types, are Chain related exactly when the eta
    bodies of two representatives at the reduced products are. *)
Lemma template_split_arity_bridge Γ Δ a a' T T' U U' na sA sB D C l na' sA' sB' D' C' l'
 sBW CW sBW' CW' f f'
 (sortedL : ∥ typing Σ Γ T (tSort U) ∥) (typedL : ∥ typing Σ Γ a T ∥)
 (eT : uc T = tProd na sA sB D C) (eC : uc C = tSort l)
 (bothL : ∥ typing Σ Γ (tProd na sA sBW D CW) (tSort U) × convSpec0 typing Σ Γ T (tProd na sA sBW D CW) (tSort U) ∥)
 (eCW : uc CW = tSort l)
 (convL : ∥ convSpec0 typing Σ Γ a f (tProd na sA sBW D CW) ∥)
 (sortedR : ∥ typing Σ Δ T' (tSort U') ∥) (typedR : ∥ typing Σ Δ a' T' ∥)
 (eT' : uc T' = tProd na' sA' sB' D' C') (eC' : uc C' = tSort l')
 (bothR : ∥ typing Σ Δ (tProd na' sA' sBW' D' CW') (tSort U') × convSpec0 typing Σ Δ T' (tProd na' sA' sBW' D' CW') (tSort U') ∥)
 (eCW' : uc CW' = tSort l')
 (convR : ∥ convSpec0 typing Σ Δ a' f' (tProd na' sA' sBW' D' CW') ∥)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (domains : ∥ PCUICConversionChain.Chain Σ Γ D D' ∥) :
 (∥ PCUICConversionChain.Chain Σ (Γ ,, vass na sA D)
      (tApp na sA sBW (lift0 1 D) (lift 1 1 CW) (lift0 1 f) (tRel 0))
      (tApp na' sA' sBW' (lift0 1 D') (lift 1 1 CW') (lift0 1 f') (tRel 0)) ∥ <->
  ∥ EC.arity_body (Σ := Σ) Γ na sA sB D C na' sA' sB' D' C' a a' ∥) /\
 ∥ EC.ctx_moves (Σ := Σ) (Γ ,, vass na sA D) (Δ ,, vass na' sA' D') ∥ /\
 ∥ typing Σ (Γ ,, vass na sA D) (tApp na sA sBW (lift0 1 D) (lift 1 1 CW) (lift0 1 f) (tRel 0)) (tSort l) ∥ /\
 ∥ typing Σ (Δ ,, vass na' sA' D') (tApp na' sA' sBW' (lift0 1 D') (lift 1 1 CW') (lift0 1 f') (tRel 0)) (tSort l') ∥.
Proof.
 destruct (tower_arity_bridge (sq wfΣ) (sq hInj) (sq hNorm) sortedL typedL eT eC bothL eCW convL) as [cl].
 destruct (tower_arity_bridge (sq wfΣ) (sq hInj) (sq hNorm) sortedR typedR eT' eC' bothR eCW' convR) as [cr].
 pose proof (tl := conv_typing wfΣ _ _ _ _ cl). pose proof (tr := conv_typing wfΣ _ _ _ _ cr).
 destruct (origin_contexts_vass (sq wfΣ) Γ Δ na na' sA sA' D D' contexts
   (sq (typing_wf_local tl.1)) (sq (typing_wf_local tr.1)) domains) as [m].
 pose proof (crm := EC.ctx_moves_conv wfΣ m cr).
 split; [|split; [exact (sq m)|split; [exact (sq tl.2)|exact (sq tr.2)]]].
 split; intros [ch]; apply sq.
 - exact (EC.chain_step_left cl (EC.chain_step_right crm ch)).
 - exact (EC.chain_step_left (conv_Sym typing Σ _ _ _ _ cl)
     (EC.chain_step_right (conv_Sym typing Σ _ _ _ _ crm) ch)).
Qed.

(** An arity entry: the checker takes the product step, head normalizes the
    two arguments and compares the eta bodies of the heads as types. *)
Lemma template_split_arity_entry_agreement Γ Δ a a' T T' U U' na sA sB D C l na' sA' sB' D' C' l'
 nh nA nh' nA' s r
 (left : C.deep_normal Σ Γ a nh T nA U) (right : C.deep_normal Σ Δ a' nh' T' nA' U')
 (sortedL : ∥ typing Σ Γ T (tSort U) ∥) (sortedR : ∥ typing Σ Δ T' (tSort U') ∥)
 (eT : uc T = tProd na sA sB D C) (eC : uc C = tSort l)
 (eT' : uc T' = tProd na' sA' sB' D' C') (eC' : uc C' = tSort l')
 (nonproofL : Sort.is_sprop U = false) (nonproofR : Sort.is_sprop U' = false)
 (nps : Sort.is_sprop s = false) (npr : Sort.is_sprop r = false)
 (names : na.(binder_relevance) = na'.(binder_relevance))
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (domains : ∥ PCUICConversionChain.Chain Σ Γ D D' ∥)
 (smaller : csize left + csize right <= comparison_forest_size evidence.1) :
 exists answer, graph body
   (split_compare (trans_local Γ) (trans T) s (trans_local Δ) (trans T') r (trans a) (trans a')) (Some answer) /\
   (answer = true <-> ∥ EC.arity_body (Σ := Σ) Γ na sA sB D C na' sA' sB' D' C' a a' ∥) /\
   (template_partial_shortcut (trans a) (trans a') = true -> answer = true).
Proof.
 pose proof (typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ left).
 pose proof (typedR := C.deep_normal_soundness Σ _ _ _ _ _ _ right).
 destruct (template_split_arity_side Γ a T U na sA sB D C l nh nA left sortedL eT eC nonproofL)
   as [sBW [CW [qL [nf [nB [ns [certL [eCW [npL [bothL [convFL [smallQL smallCL]]]]]]]]]]]].
 destruct (template_split_arity_side Δ a' T' U' na' sA' sB' D' C' l' nh' nA' right sortedR eT' eC' nonproofR)
   as [sBW' [CW' [qR [nf' [nB' [ns' [certR [eCW' [npR [bothR [convFR [smallQR smallCR]]]]]]]]]]]].
 destruct (template_partial_shortcut (trans a) (trans a')) eqn:shortcut.
 - exists true. split; [apply template_backend_compare_shortcut; exact shortcut|].
   split; [|reflexivity]. split; [intros _|reflexivity].
   pose proof (join := template_partial_shortcut_sound wfΣ hInj hNorm _ _ Γ Δ shortcut).
   destruct (join _ _ typedL typedR) as [[t' [u' [cL [cR erased]]]]].
   destruct bothL as [[typedW convW]], bothR as [[typedW' convW']].
   destruct (template_split_arity_bridge Γ Δ a a' T T' U U' na sA sB D C l na' sA' sB' D' C' l'
     sBW CW sBW' CW' t' u' sortedL (sq typedL) eT eC (sq (typedW, convW)) eCW
     (sq (conv_Conv typing Σ Γ _ _ _ _ _ cL typedW convW))
     sortedR (sq typedR) eT' eC' (sq (typedW', convW')) eCW'
     (sq (conv_Conv typing Σ Δ _ _ _ _ _ cR typedW' convW')) contexts domains)
     as [bridge [[m] [[tyL] [tyR]]]].
   apply bridge. apply sq.
   refine (movable_erased_type_chain _ tyL (EC.ctx_moves_typing wfΣ m tyR)).
   cbn. now rw !PCUICEraseAnnotations.erase_lift erased.
 - destruct (template_split_arity_bridge Γ Δ a a' T T' U U' na sA sB D C l na' sA' sB' D' C' l'
     sBW CW sBW' CW' qL.(head_task_end) qR.(head_task_end) sortedL (sq typedL) eT eC bothL eCW convFL
     sortedR (sq typedR) eT' eC' bothR eCW' convFR contexts domains)
     as [bridge [moves' _]].
   assert (head_lower : forall Γ0 t (query : template_head_task (Σ := Σ) Γ0 t),
     template_head_task_size query < csize left \/ template_head_task_size query < csize right ->
     template_partial_evidence_lt (template_task_forest (task_head Γ0 t query),
       template_task_syntax (task_head Γ0 t query)) evidence).
   { intros Γ0 t query bound. left. cbn [fst]. rw template_task_forest_size.
     change (template_head_task_size query < comparison_forest_size evidence.1). lia. }
   destruct sortedL as [sortedL], sortedR as [sortedR].
   assert (relL : is_relevant typing Σ Γ T) by nonproof_relevant sortedL nonproofL.
   assert (relR : is_relevant typing Σ Δ T') by nonproof_relevant sortedR nonproofR.
   pose proof (runL := earlier_heads _ _ qL (head_lower _ _ qL (or_introl smallQL)) _ typedL relL).
   pose proof (runR := earlier_heads _ _ qR (head_lower _ _ qR (or_intror smallQR)) _ typedR relR).
   destruct (template_split_sort_values_agreement _ _ _ _ l l' _ _ _ _ _ _ certL certR npL npR moves'
     ltac:(lia)) as [answer [computed spec]].
   exists answer. split; [|split; [exact (iff_trans spec bridge)|discriminate]].
   rw !template_trans_eta !trans_local_assumption in computed.
   rw (trans_up_core T) eT (trans_up_core T') eT'. cbn [trans].
   assert (native : template_native_disjoint (trans a) (trans a') = false).
   { destruct convFL as [converted].
     eapply (template_native_disjoint_function_false wfΣ hNorm hInj).
     exact (conv_typing wfΣ _ _ _ _ converted).1. }
   eapply template_backend_function_eta;
     [exact shortcut|now rw nps|exact native|apply template_backend_whnf_product|apply template_backend_whnf_product
     |rw names; apply ReflectEq.eqb_refl|exact runL|exact runR|].
   rw (trans_up_core C) eC (trans_up_core C') eC'. cbn [trans].
   eapply template_split_compare_relevance;
     [| |eapply template_movable_compare_assigned_sorts; exact computed].
   + cbn. now rw nps.
   + cbn. now rw npr.
Qed.

Variable earlier_values : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence ->
 template_split_value_agreement declarations child.

Section Walk.
Context (Γ Δ : context) (u u' : Instance.t) (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (L R : nat) (bounded : L + R <= comparison_forest_size evidence.1).

Let B : nat -> nat -> Prop := fun bl br => bl = L /\ br = R.
Let inhab : exists bl br, B bl br := ex_intro _ L (ex_intro _ R (conj eq_refl eq_refl)).
Let rsort (d : context_decl) := template_relevance_sort d.(decl_name).(binder_relevance).

(** One entry of the declared telescope of a movable block. *)
Lemma template_split_movable_entry pre s s' d tel a a' args args'
 (hm : entry_movable pre (decl_type d) = true)
 (mov : movable_tel pre (d :: tel) = true) (inv : NW.walk_inv (Σ := Σ) Γ pre s s')
 (ecover : NW.entry_cover (Σ := Σ) Γ Δ B a a' (subst0 s (decl_type d)@[u]) (subst0 s' (decl_type d)@[u'])
   (subst_instance_sort u (decl_sort d)) (subst_instance_sort u' (decl_sort d)))
 (relL : Sort.is_sprop (rsort d) = Sort.is_sprop (subst_instance_sort u (decl_sort d)))
 (relR : Sort.is_sprop (rsort d) = Sort.is_sprop (subst_instance_sort u' (decl_sort d))) :
 exists answer, graph body
   (split_compare (trans_local Γ) (trans (subst0 s (decl_type d)@[u])) (rsort d)
     (trans_local Δ) (trans (subst0 s' (decl_type d)@[u'])) (rsort d) (trans a) (trans a')) (Some answer) /\
   (answer = true -> ∥ EC.entry_goal (Σ := Σ) Γ u u' s s' (decl_type d) a a' ∥ /\
      NW.walk_inv (Σ := Σ) Γ (PCUICEraseAnnotations.erase_annotations (decl_type d) :: pre) (a :: s) (a' :: s')) /\
   (answer = false -> ∥ EC.args_goal (Σ := Σ) Γ u u' s s' (d :: tel) (a :: args) (a' :: args') ∥ -> False) /\
   (template_partial_shortcut (trans a) (trans a') = true -> answer = true).
Proof.
 pose proof (sortedL := NW.entry_cover_left_sorted Γ Δ B inhab ecover).
 pose proof (sortedR := NW.entry_cover_right_sorted Γ Δ B inhab ecover).
 destruct (ecover L R (conj eq_refl eq_refl))
   as [[nh [nA [tyL [dL smallL]]]] [nh' [nA' [tyR [dR smallR]]]]].
 unfold NW.csize in smallL, smallR.
 change (csize dL < L) in smallL. change (csize dR < R) in smallR.
 assert (shortcut_answer : forall A0 s0 B0 r0 answer,
   graph body (split_compare (trans_local Γ) A0 s0 (trans_local Δ) B0 r0 (trans a) (trans a')) (Some answer) ->
   template_partial_shortcut (trans a) (trans a') = true -> answer = true).
 { intros A0 s0 B0 r0 answer computed shortcut.
   pose proof (same := graph_functional body _ _ _ computed
     (template_backend_compare_shortcut _ _ _ _ _ _ _ _ _ _ shortcut)).
   now injection same. }
 destruct (NW.entry_kind d.(decl_type))
   as [[[l e]|[na [sA [sB [D [C [j [l [e [eD eC]]]]]]]]]]|other].
 - pose proof (eL := PCUICTowerNormal.up_core_subst_inst_sort _ s 0 u _ e).
   pose proof (eR := PCUICTowerNormal.up_core_subst_inst_sort _ s' 0 u' _ e).
   destruct (template_split_sort_entry_agreement Γ Δ a a' _ _ _ _ _ _ _ _ _ _ dL dR
     sortedL sortedR eL eR contexts ltac:(lia)) as [answer [computed spec]].
   destruct sortedL as [sortedL'], sortedR as [sortedR'].
   pose proof (npL := PCUICTowerNormal.tower_sort_not_sprop wfΣ hNorm hInj _ _ _ _ sortedL' eL).
   pose proof (npR := PCUICTowerNormal.tower_sort_not_sprop wfΣ hNorm hInj _ _ _ _ sortedR' eR).
   assert (run : graph body
     (split_compare (trans_local Γ) (trans (subst0 s (decl_type d)@[u])) (rsort d)
       (trans_local Δ) (trans (subst0 s' (decl_type d)@[u'])) (rsort d) (trans a) (trans a')) (Some answer)).
   { rw (trans_up_core (subst0 s (decl_type d)@[u])) eL (trans_up_core (subst0 s' (decl_type d)@[u'])) eR.
     cbn [trans].
     eapply template_split_compare_relevance;
       [| |eapply template_movable_compare_assigned_sorts; exact computed].
     - rw relL npL. reflexivity.
     - rw relR npR. reflexivity. }
   exists answer. split; [exact run|]. split; [|split].
   + intro accepted. pose proof (yes := proj1 spec accepted). split.
     * exact (NW.walk_sort_goal (sq wfΣ) Γ u u' e yes).
     * rw (NW.kind_sort_erased e). exact (NW.walk_inv_sort Γ inv yes).
   + intros rejected. apply (NW.walk_sort_refuted Γ Δ u u' B inhab e ecover).
     intro yes. rw (proj2 spec yes) in rejected. discriminate.
   + exact (shortcut_answer _ _ _ _ _ run).
 - pose proof (dom := NW.walk_arity_domains (sq wfΣ) Γ Δ u u' contexts B inhab mov inv e eD eC ecover).
   pose proof (eT := PCUICTowerNormal.up_core_subst_inst_prod _ s 0 u _ _ _ _ _ e).
   pose proof (eCs := PCUICTowerNormal.up_core_subst_inst_sort _ s 1 u _ eC).
   pose proof (eT' := PCUICTowerNormal.up_core_subst_inst_prod _ s' 0 u' _ _ _ _ _ e).
   pose proof (eCs' := PCUICTowerNormal.up_core_subst_inst_sort _ s' 1 u' _ eC).
   pose proof (npL := NW.arity_entry_nonproof (sq wfΣ) (sq hNorm) (sq hInj) s u _ e eC sortedL).
   pose proof (npR := NW.arity_entry_nonproof (sq wfΣ) (sq hNorm) (sq hInj) s' u' _ e eC sortedR).
   destruct (template_split_arity_entry_agreement Γ Δ a a' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     _ _ _ _ (rsort d) (rsort d) dL dR sortedL sortedR eT eCs eT' eCs' npL npR
     ltac:(rw relL; exact npL) ltac:(rw relR; exact npR) eq_refl contexts (proj1 dom) ltac:(lia))
     as [answer [computed [spec shortcut]]].
   exists answer. split; [exact computed|]. split; [|split; [|exact shortcut]].
   + intro accepted. pose proof (yes := proj1 spec accepted). split.
     * exact (NW.walk_arity_goal (sq wfΣ) Γ u u' e eD eC (proj1 (proj2 dom)) (proj2 (proj2 dom)) yes).
     * apply NW.walk_inv_other; [|exact inv].
       destruct (NW.kind_arity_erased e eD eC) as [n0 [a0 [b0 ee]]]. rw ee. discriminate.
   + intros rejected.
     apply (NW.walk_arity_refuted (sq wfΣ) Γ Δ u u' B inhab e eD eC (proj1 (proj2 dom)) (proj2 (proj2 dom)) ecover).
     intro yes. rw (proj2 spec yes) in rejected. discriminate.
 - pose proof (common := NW.other_retype (sq wfΣ) (sq hNorm) (sq hInj) Γ Δ u u' contexts hm other inv
     sortedL sortedR (NW.entry_cover_right_typed Γ Δ B inhab ecover)).
   destruct (template_split_retained_argument_agreement declarations evidence earlier_values
     Γ Δ a a' _ _ _ _ _ _ _ _ dL dR contexts common
     (NW.instance_sort_relevance u u' d.(decl_sort)) ltac:(lia)) as [answer [computed spec]].
   assert (run : graph body
     (split_compare (trans_local Γ) (trans (subst0 s (decl_type d)@[u])) (rsort d)
       (trans_local Δ) (trans (subst0 s' (decl_type d)@[u'])) (rsort d) (trans a) (trans a')) (Some answer)).
   { eapply template_split_compare_relevance; [| |exact computed]; symmetry; assumption. }
   exists answer. split; [exact run|]. split; [|split].
   + intro accepted. pose proof (yes := proj1 spec accepted). split.
     * exact (NW.walk_other_goal (sq wfΣ) Γ Δ u u' B inhab other ecover yes).
     * exact (NW.walk_inv_other Γ (NW.other_not_sort (sq wfΣ) (sq hNorm) (sq hInj) Γ u other sortedL) inv).
   + intros rejected. apply (NW.walk_other_refuted Γ Δ u u' B inhab other ecover).
     intro yes. rw (proj2 spec yes) in rejected. discriminate.
   + exact (shortcut_answer _ _ _ _ _ run).
Qed.

Lemma template_split_movable_nil_absurd Θ σ v d tel n :
 decl_body d = None -> C.deep_args Σ Θ [] (subst_telescope σ 0 (d :: tel)@[v]) n -> False.
Proof.
 destruct d as [na [b|] ty so]; [discriminate|]. intros _ w.
 destruct (NW.deep_args_transport _ _ _ _ _ (PCUICContextSubst.subst_telescope_cons σ 0 _ tel@[v]) w) as [w' _].
 cbn in w'. depelim w'.
Qed.

Definition template_movable_relevances (v : Instance.t) (tel : context) : Prop :=
 Forall (fun d => decl_body d = None ->
   Sort.is_sprop (rsort d) = Sort.is_sprop (subst_instance_sort v (decl_sort d))) tel.

(** The walk of the checker along the declared telescope of a movable block
    decides the agreement of the two argument lists against [args_chain]. *)
Theorem template_split_movable_walk tel :
 forall pre s s' args args' S Tb S' Tb',
 movable_tel pre tel = true -> NW.walk_inv (Σ := Σ) Γ pre s s' ->
 NW.args_cover (Σ := Σ) Γ Δ u u' B s s' tel args args' ->
 template_movable_relevances u tel -> template_movable_relevances u' tel ->
 exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
   (trans (it_mkProd_or_LetIn (List.rev (subst_telescope s 0 tel@[u])) S Tb))
   (trans (it_mkProd_or_LetIn (List.rev (subst_telescope s' 0 tel@[u'])) S' Tb'))
   (map trans args) (map trans args')) (Some answer) /\
   (answer = true <-> ∥ EC.args_goal (Σ := Σ) Γ u u' s s' tel args args' ∥) /\
   (All2 (fun a b => template_partial_shortcut (trans a) (trans b) = true) args args' -> answer = true).
Proof.
 induction tel as [|d tel ih];
   intros pre s s' args args' S Tb S' Tb' mov inv cover relL relR;
   destruct (cover L R (conj eq_refl eq_refl)) as [[n [wl _]] [m [wr _]]].
 - destruct args as [|a args]; [|exfalso; cbn in wl; depelim wl].
   destruct args' as [|a' args']; [|exfalso; cbn in wr; depelim wr].
   exists true. split; [constructor|]. split; [|reflexivity].
   split; [intros _; exact (sq (EC.args_goal_nil Γ u u' s s'))|reflexivity].
 - pose proof (nolet := fst (fst (NW.movable_cons_inv mov))).
   pose proof (hm := snd (fst (NW.movable_cons_inv mov))).
   pose proof (mov' := snd (NW.movable_cons_inv mov)).
   destruct args as [|a args]; [exfalso; exact (template_split_movable_nil_absurd _ _ _ _ _ _ nolet wl)|].
   destruct args' as [|a' args']; [exfalso; exact (template_split_movable_nil_absurd _ _ _ _ _ _ nolet wr)|].
   pose proof (ecover := NW.args_cover_head Γ Δ u u' B nolet cover).
   pose proof (cover' := NW.args_cover_tail Γ Δ u u' B nolet cover).
   destruct (template_split_movable_entry pre s s' d tel a a' args args' hm mov inv ecover
     (Forall_inv relL nolet) (Forall_inv relR nolet)) as [answer [argument [yes [no shortcut]]]].
   assert (step : forall result,
     exec (if answer then TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
       (trans (it_mkProd_or_LetIn (List.rev (subst_telescope (a :: s) 0 tel@[u])) S
          (subst [a] #|subst_telescope s 1 tel@[u]| Tb)))
       (trans (it_mkProd_or_LetIn (List.rev (subst_telescope (a' :: s') 0 tel@[u'])) S'
          (subst [a'] #|subst_telescope s' 1 tel@[u']| Tb')))
       (map trans args) (map trans args') else o_ret (Some false)) result ->
     exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
       (trans (it_mkProd_or_LetIn (List.rev (subst_telescope s 0 (d :: tel)@[u])) S Tb))
       (trans (it_mkProd_or_LetIn (List.rev (subst_telescope s' 0 (d :: tel)@[u'])) S' Tb'))
       (map trans (a :: args)) (map trans (a' :: args'))) result).
   { intros result rest. destruct d as [na [b|] ty so]; [discriminate nolet|].
     replace (subst_instance u (({| decl_name := na; decl_body := None; decl_type := ty; decl_sort := so |} :: tel) : context))
       with (subst_instance u {| decl_name := na; decl_body := None; decl_type := ty; decl_sort := so |} :: subst_instance u tel) by reflexivity.
     replace (subst_instance u' (({| decl_name := na; decl_body := None; decl_type := ty; decl_sort := so |} :: tel) : context))
       with (subst_instance u' {| decl_name := na; decl_body := None; decl_type := ty; decl_sort := so |} :: subst_instance u' tel) by reflexivity.
     rw !PCUICContextSubst.subst_telescope_cons !TemplateConversionSimulations.TemplateConversionTelescope.template_telescope_product_cons.
     cbn [subst_instance subst_instance_decl map_decl map_decl_su decl_body decl_type decl_name decl_sort option_map mkProd_or_LetIn trans map].
     eapply template_backend_arguments_cons;
       [apply template_backend_whnf_product|apply template_backend_whnf_product
       |apply ReflectEq.eqb_refl|exact argument|].
     rw -(trans_subst _ [a] 0) -(trans_subst _ [a'] 0).
     rw !TemplateConversionSplitNeutrals.TemplateConversionTwoContextsDeclaredArguments.template_split_subst_products !PCUICTelescopeType.subst_telescope_cons_subst.
     exact rest. }
   destruct answer.
   + destruct (yes eq_refl) as [entry inv'].
     destruct (ih _ _ _ args args' S
       (subst [a] #|subst_telescope s 1 tel@[u]| Tb) S'
       (subst [a'] #|subst_telescope s' 1 tel@[u']| Tb') mov' inv' cover'
       (Forall_inv_tail relL) (Forall_inv_tail relR)) as [last [continued [sound shortcuts]]].
     exists last. split; [exact (step _ continued)|]. split.
     * split.
       -- intro accepted. exact (NW.walk_cons Γ u u' entry (proj1 sound accepted)).
       -- intros [goal]. apply (proj2 sound). exact (sq (EC.args_goal_cons_inv goal).2).
     * intro all_shortcuts. depelim all_shortcuts. apply shortcuts. assumption.
   + exists false. split; [apply step; constructor|]. split.
     * split; [discriminate|]. intro goal. exfalso. exact (no eq_refl goal).
     * intro all_shortcuts. depelim all_shortcuts. apply shortcut. assumption.
Qed.

(** The same walk along a movable prefix of a telescope, followed by any
    walk of the remaining entries (the parameters of a constructor node,
    then its fields). *)
Theorem template_split_movable_prefix_walk tel :
 forall pre s s' args args' rest rest' ftel S Tb S' Tb' (Q : Prop),
 #|args| = #|tel| -> #|args'| = #|tel| ->
 movable_tel pre tel = true -> NW.walk_inv (Σ := Σ) Γ pre s s' ->
 NW.args_cover (Σ := Σ) Γ Δ u u' B s s' (tel ++ ftel) (args ++ rest) (args' ++ rest') ->
 template_movable_relevances u tel -> template_movable_relevances u' tel ->
 (forall X Y,
   NW.args_cover (Σ := Σ) Γ Δ u u' B (List.rev_append args s) (List.rev_append args' s') ftel rest rest' ->
   exists k, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
     (trans (it_mkProd_or_LetIn (List.rev (subst_telescope (List.rev_append args s) 0 ftel@[u])) S X))
     (trans (it_mkProd_or_LetIn (List.rev (subst_telescope (List.rev_append args' s') 0 ftel@[u'])) S' Y))
     (map trans rest) (map trans rest')) (Some k) /\
     (k = true <-> Q) /\
     (All2 (fun a b => template_partial_shortcut (trans a) (trans b) = true) rest rest' -> k = true)) ->
 exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
   (trans (it_mkProd_or_LetIn (List.rev (subst_telescope s 0 (tel ++ ftel)@[u])) S Tb))
   (trans (it_mkProd_or_LetIn (List.rev (subst_telescope s' 0 (tel ++ ftel)@[u'])) S' Tb'))
   (map trans (args ++ rest)) (map trans (args' ++ rest'))) (Some answer) /\
   (answer = true <-> ∥ EC.args_goal (Σ := Σ) Γ u u' s s' tel args args' ∥ /\ Q) /\
   (All2 (fun a b => template_partial_shortcut (trans a) (trans b) = true)
     (args ++ rest) (args' ++ rest') -> answer = true).
Proof.
 induction tel as [|d tel ih];
   intros pre s s' args args' rest rest' ftel S Tb S' Tb' Q lenL lenR mov inv cover relL relR cont.
 - destruct args as [|a args]; [|discriminate lenL].
   destruct args' as [|a' args']; [|discriminate lenR].
   cbn [app] in cover |- *.
   destruct (cont Tb Tb' cover) as [k [run [spec shortcuts]]].
   exists k. split; [exact run|]. split; [|exact shortcuts].
   split.
   + intro yes. split; [exact (sq (EC.args_goal_nil Γ u u' s s'))|exact (proj1 spec yes)].
   + intros [_ q]. exact (proj2 spec q).
 - pose proof (nolet := fst (fst (NW.movable_cons_inv mov))).
   pose proof (hm := snd (fst (NW.movable_cons_inv mov))).
   pose proof (mov' := snd (NW.movable_cons_inv mov)).
   destruct args as [|a args]; [discriminate lenL|].
   destruct args' as [|a' args']; [discriminate lenR|].
   change ((d :: tel) ++ ftel) with (d :: (tel ++ ftel)) in cover |- *.
   change ((a :: args) ++ rest) with (a :: (args ++ rest)) in cover |- *.
   change ((a' :: args') ++ rest') with (a' :: (args' ++ rest')) in cover |- *.
   pose proof (ecover := NW.args_cover_head Γ Δ u u' B nolet cover).
   pose proof (cover' := NW.args_cover_tail Γ Δ u u' B nolet cover).
   destruct (template_split_movable_entry pre s s' d tel a a' args args' hm mov inv ecover
     (Forall_inv relL nolet) (Forall_inv relR nolet)) as [answer [argument [yes [no shortcut]]]].
   assert (step : forall result,
     exec (if answer then TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
       (trans (it_mkProd_or_LetIn (List.rev (subst_telescope (a :: s) 0 (tel ++ ftel)@[u])) S
          (subst [a] #|subst_telescope s 1 (tel ++ ftel)@[u]| Tb)))
       (trans (it_mkProd_or_LetIn (List.rev (subst_telescope (a' :: s') 0 (tel ++ ftel)@[u'])) S'
          (subst [a'] #|subst_telescope s' 1 (tel ++ ftel)@[u']| Tb')))
       (map trans (args ++ rest)) (map trans (args' ++ rest')) else o_ret (Some false)) result ->
     exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
       (trans (it_mkProd_or_LetIn (List.rev (subst_telescope s 0 (d :: (tel ++ ftel))@[u])) S Tb))
       (trans (it_mkProd_or_LetIn (List.rev (subst_telescope s' 0 (d :: (tel ++ ftel))@[u'])) S' Tb'))
       (map trans (a :: (args ++ rest))) (map trans (a' :: (args' ++ rest')))) result).
   { intros result tail. destruct d as [na [b|] ty so]; [discriminate nolet|].
     replace (subst_instance u (({| decl_name := na; decl_body := None; decl_type := ty; decl_sort := so |} :: (tel ++ ftel)) : context))
       with (subst_instance u {| decl_name := na; decl_body := None; decl_type := ty; decl_sort := so |} :: subst_instance u (tel ++ ftel)) by reflexivity.
     replace (subst_instance u' (({| decl_name := na; decl_body := None; decl_type := ty; decl_sort := so |} :: (tel ++ ftel)) : context))
       with (subst_instance u' {| decl_name := na; decl_body := None; decl_type := ty; decl_sort := so |} :: subst_instance u' (tel ++ ftel)) by reflexivity.
     rw !PCUICContextSubst.subst_telescope_cons !TemplateConversionSimulations.TemplateConversionTelescope.template_telescope_product_cons.
     cbn [subst_instance subst_instance_decl map_decl map_decl_su decl_body decl_type decl_name decl_sort option_map mkProd_or_LetIn trans map].
     eapply template_backend_arguments_cons;
       [apply template_backend_whnf_product|apply template_backend_whnf_product
       |apply ReflectEq.eqb_refl|exact argument|].
     rw -(trans_subst _ [a] 0) -(trans_subst _ [a'] 0).
     rw !TemplateConversionSplitNeutrals.TemplateConversionTwoContextsDeclaredArguments.template_split_subst_products !PCUICTelescopeType.subst_telescope_cons_subst.
     exact tail. }
   destruct answer.
   + destruct (yes eq_refl) as [entry inv'].
     destruct (ih _ _ _ args args' rest rest' ftel S
       (subst [a] #|subst_telescope s 1 (tel ++ ftel)@[u]| Tb) S'
       (subst [a'] #|subst_telescope s' 1 (tel ++ ftel)@[u']| Tb') Q
       ltac:(now injection lenL) ltac:(now injection lenR) mov' inv' cover'
       (Forall_inv_tail relL) (Forall_inv_tail relR) cont) as [last [continued [sound shortcuts]]].
     exists last. split; [exact (step _ continued)|]. split.
     * split.
       -- intro accepted. destruct (proj1 sound accepted) as [goal q].
          split; [exact (NW.walk_cons Γ u u' entry goal)|exact q].
       -- intros [[goal] q]. apply (proj2 sound). split; [|exact q].
          exact (sq (EC.args_goal_cons_inv goal).2).
     * intro all_shortcuts. depelim all_shortcuts. apply shortcuts. assumption.
   + exists false. split; [apply step; constructor|]. split.
     * split; [discriminate|]. intros [goal _]. exfalso. exact (no eq_refl goal).
     * intro all_shortcuts. depelim all_shortcuts. apply shortcut. assumption.
Qed.

End Walk.

(** The masked test of a head, read on each side of the split on the mask. *)
Lemma template_masked_none ind md id u v :
 declared_inductive Σ ind md id -> ind_var ind md id = None ->
 (template_masked_compare (template_universes Σ) ind u v = Some true <->
  PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) u v).
Proof.
 intros declared hv.
 rw (TemplateConversionFoundations.TemplateConversionCase.template_universes_masked_eqb wfΣ ind md id u v declared).
 unfold PCUICDeepNormal.iota_instance_eqb. rw hv. split.
 - intro e. injection e as e. now apply PCUICNormalSound.normal_instance_eqb_spec in e.
 - intro e. f_equal. now apply PCUICNormalSound.normal_instance_eqb_spec.
Qed.

Lemma template_masked_some ind md id w u v :
 declared_inductive Σ ind md id -> ind_var ind md id = Some w ->
 (template_masked_compare (template_universes Σ) ind u v = Some true <->
  PCUICNormalForms.normal_form_eqb Σ (PCUICNormalForms.masked_instance w u) (PCUICNormalForms.masked_instance w v) = true).
Proof.
 intros declared hv.
 rw (TemplateConversionFoundations.TemplateConversionCase.template_universes_masked_eqb wfΣ ind md id u v declared).
 unfold PCUICDeepNormal.iota_instance_eqb. rw hv. split.
 - intro e. now injection e.
 - intro e. now f_equal.
Qed.

Lemma movable_tel_app_l a : forall pre b, movable_tel pre (a ++ b) = true -> movable_tel pre a = true.
Proof.
 induction a as [|d a ih]; intros pre b h; [reflexivity|].
 cbn [app movable_tel] in h |- *. apply andb_true_iff in h as [h1 h2].
 rw h1. exact (ih _ _ h2).
Qed.

Lemma movable_tel_assumptions a : forall pre, movable_tel pre a = true -> context_assumptions a = #|a|.
Proof.
 induction a as [|[na [b|] ty so] a ih]; intros pre h; [reflexivity|discriminate h|].
 cbn [movable_tel decl_body] in h. apply andb_true_iff in h as [_ h].
 cbn. f_equal. exact (ih _ h).
Qed.

Lemma args_goal_app_prefix Γ u u' tel : forall s s' tel' a a' b b',
 #|a| = #|tel| -> #|a'| = #|tel| ->
 EC.args_goal (Σ := Σ) Γ u u' s s' (tel ++ tel') (a ++ b) (a' ++ b') ->
 EC.args_goal (Σ := Σ) Γ u u' s s' tel a a'.
Proof.
 induction tel as [|d tel ih]; intros s s' tel' a a' b b' la la' g.
 - destruct a; [|discriminate la]. destruct a'; [|discriminate la'].
   exact (EC.args_goal_nil Γ u u' s s').
 - destruct a as [|x a]; [discriminate la|]. destruct a' as [|x' a']; [discriminate la'|].
   cbn [app] in g. destruct (EC.args_goal_cons_inv g) as [e g'].
   apply EC.args_goal_cons; [exact e|].
   exact (ih _ _ _ _ _ _ _ ltac:(now injection la) ltac:(now injection la') g').
Qed.

Lemma template_split_telescope_relevances_subst s k tel :
 template_split_telescope_relevances tel ->
 template_split_telescope_relevances (subst_telescope s k tel).
Proof.
 unfold template_split_telescope_relevances, subst_telescope.
 intro h. unfold mapi. generalize 0 as j. induction h as [|x l hx _ ih]; intro j; [constructor|].
 cbn [mapi_rec]. constructor; [|exact (ih (S j))].
 destruct x as [na [b|] ty so]; cbn in hx |- *; [intro e; discriminate e|exact hx].
Qed.

Lemma template_split_subst_products_all values tel s T :
 subst0 values (it_mkProd_or_LetIn (List.rev tel) s T) =
 it_mkProd_or_LetIn (List.rev (subst_telescope values 0 tel)) s
   (subst values #|tel| T).
Proof.
 rw PCUICLiftSubst.subst_it_mkProd_or_LetIn PCUICAnnotatedBeta.rev_subst_telescope List.length_rev Nat.add_0_r.
 reflexivity.
Qed.

Section Nodes.
Context (translated : template_environment_view Σ declarations)
 {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}
 (Γ Δ : context) (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥).

Lemma template_movable_relevances_typed Θ v tel :
 wf_local Σ (Θ ,,, List.rev (List.rev tel)@[v]) -> template_movable_relevances v (List.rev tel).
Proof.
 intro wfl.
 pose proof (rel := template_split_telescope_relevances_typed _ _ wfl).
 unfold template_split_telescope_relevances in rel.
 apply Forall_map_inv in rel. refine (Forall_impl rel _).
 intros d h nolet. apply h. destruct d as [na [b|] ty so]; [discriminate nolet|reflexivity].
Qed.

(** Two nodes of one movable block: the masked test of the instances at the
    head, then the walk of the declared telescope (TO_REVIEW note 162). *)
Theorem template_split_movable_inductive_node_agreement ind inst args md id v n T
 (declared : declared_inductive Σ ind md id)
 (hv : ind_var ind md id = Some v)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
 (typed : typing Σ Γ (tInd ind inst args) T)
 (left : C.deep_args Σ Γ args (List.rev (ind_telescope md id inst)) n)
 ind' inst' args' md' id' m U
 (declared' : declared_inductive Σ ind' md' id')
 (consistent' : consistent_instance_ext Σ md'.(ind_universes) inst')
 (own : typing Σ Δ (tInd ind' inst' args') U)
 (right : C.deep_args Σ Δ args' (List.rev (ind_telescope md' id' inst')) m)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
 exists answer, graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) (Some answer) /\
   (answer = true <->
     template_global_head_agree Σ (Ast.tInd ind inst) (Ast.tInd ind' inst') /\
     ∥ EC.args_goal (Σ := Σ) Γ inst inst' [] [] (ind_declared_telescope md id) args args' ∥).
Proof.
 apply template_split_global_node_agreement; [reflexivity|reflexivity|].
 intros [family instances]. subst ind'.
 destruct (PCUICGlobalEnv.declared_inductive_inj
   (PCUICTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (PCUICTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')) as [em ei].
 subst md' id'.
 pose proof (localL := (conv_boundary_ind_telescope (wfΣ := wfΣ) (typing_wf_local typed) declared consistent).1).
 pose proof (localR := (conv_boundary_ind_telescope (wfΣ := wfΣ) (typing_wf_local own) declared' consistent').1).
 assert (tel : forall w, List.rev (ind_telescope md id w) =
   subst_telescope [] 0 (subst_instance w (ind_declared_telescope md id))).
 { intro w. rw PCUICCtxInst.subst_telescope_empty. unfold ind_telescope, ind_declared_telescope.
   apply PCUICUnivSubst.rev_subst_instance. }
 assert (cover : NW.args_cover (Σ := Σ) Γ Δ inst inst' (fun bl br => bl = csize left /\ br = csize right)
   [] [] (ind_declared_telescope md id) args args').
 { intros bl br [-> ->]. split.
   - destruct (NW.deep_args_transport _ _ _ _ _ (tel inst) left) as [l' e]. exists n, l'.
     rw e. apply Nat.le_refl.
   - destruct (NW.deep_args_transport _ _ _ _ _ (tel inst') right) as [r' e]. exists m, r'.
     rw e. apply Nat.le_refl. }
 assert (mov : movable_tel [] (ind_declared_telescope md id) = true).
 { apply (ind_movable_tel ind). exact (PCUICChainCollapse.ind_var_movable _ _ _ _ hv).1. }
 assert (inv : NW.walk_inv (Σ := Σ) Γ [] [] []).
 { intros j l e. destruct j; discriminate e. }
 assert (relevances : forall Θ w, wf_local Σ (Θ ,,, ind_telescope md id w) ->
   template_movable_relevances w (ind_declared_telescope md id)).
 { intros Θ w wfl. apply (template_movable_relevances_typed Θ).
   rw -PCUICUnivSubst.rev_subst_instance List.rev_involutive. exact wfl. }
 destruct (template_split_movable_walk Γ Δ inst inst' contexts _ _ bounded
   (ind_declared_telescope md id) [] [] [] args args'
   (Sort.super (subst_instance inst id.(ind_sort))) (tSort (subst_instance inst id.(ind_sort)))
   (Sort.super (subst_instance inst' id.(ind_sort))) (tSort (subst_instance inst' id.(ind_sort)))
   mov inv cover (relevances _ _ localL) (relevances _ _ localR)) as [answer [computed [correct shortcuts]]].
 rw -!tel !List.rev_involutive in computed.
 eexists _, _, answer. split.
 - exact (template_split_infer_bare_inductive wfΣ translated (template_universes Σ) Γ ind inst md id declared).
 - split.
   + exact (template_split_infer_bare_inductive wfΣ translated (template_universes Σ) Δ ind inst' md id declared').
   + split; [exact computed|]. split; [exact correct|].
     intro paired. apply shortcuts. exact (All2_map_inv paired).
Qed.

(** Two constructor nodes of one movable block: the masked test of the
    instances at the head, the walk of the parameters along the movable
    prefix, then the fields, the right ones read at the left parameters
    (TO_REVIEW note 162). *)
Theorem template_split_movable_constructor_node_agreement ind k inst args md id cd v n T
 (declared : declared_constructor Σ (ind,k) md id cd)
 (hv : ind_var ind md id = Some v)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
 (typed : typing Σ Γ (tConstruct ind k inst args) T)
 (left : C.deep_args Σ Γ args (List.rev (cstr_telescope ind md cd inst)) n)
 ind' k' inst' args' md' id' cd' m U
 (declared' : declared_constructor Σ (ind',k') md' id' cd')
 (consistent' : consistent_instance_ext Σ md'.(ind_universes) inst')
 (common_typed : typing Σ Γ (tConstruct ind' k' inst' args') T)
 (own : typing Σ Δ (tConstruct ind' k' inst' args') U)
 (right : C.deep_args Σ Δ args' (List.rev (cstr_telescope ind' md' cd' inst')) m)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
 exists answer, graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tConstruct ind k inst args)) (trans (tConstruct ind' k' inst' args'))) (Some answer) /\
   (answer = true <->
     template_global_head_agree Σ (Ast.tConstruct ind k inst) (Ast.tConstruct ind' k' inst') /\
     ∥ conv_ctx_inst (fun Ξ a b A => convSpec0 typing Σ Ξ a b A) Γ args
         (firstn md.(ind_npars) args ++ skipn md.(ind_npars) args')
         (List.rev (cstr_telescope ind md cd inst)) ∥).
Proof.
 apply template_split_global_node_agreement; [reflexivity|reflexivity|].
 intros [family [index _]]. subst ind' k'.
 destruct (PCUICGlobalEnv.declared_constructor_inj
   (PCUICTyping.declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (PCUICTyping.declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared'))
   as [-> [-> <-]].
 pose proof (npars := onNpars (PCUICWeakeningEnvTyp.on_declared_inductive (proj1 declared)).1).
 pose proof (m0 := ind_movable_tel ind md id (PCUICChainCollapse.ind_var_movable _ _ _ _ hv).1).
 unfold app_context in m0. rw List.rev_app_distr in m0.
 pose proof (movP := movable_tel_app_l _ _ _ m0).
 pose proof (lenP := movable_tel_assumptions _ _ movP).
 rw context_assumptions_rev List.length_rev in lenP.
 assert (ca : forall w, context_assumptions (List.rev (subst_instance w md.(ind_params))) =
   #|List.rev (subst_instance w md.(ind_params))|).
 { intro w. rw context_assumptions_rev List.length_rev context_assumptions_subst_instance subst_instance_length.
   exact lenP. }
 assert (split_tel : forall w, List.rev (cstr_telescope ind md cd w) =
   List.rev (subst_instance w md.(ind_params)) ++ List.rev (subst_instance w cd.(cstr_args))).
 { intro w. unfold cstr_telescope, app_context. apply List.rev_app_distr. }
 assert (tel : forall w, List.rev (cstr_telescope ind md cd w) =
   subst_telescope [] 0 (subst_instance w (List.rev md.(ind_params) ++ List.rev cd.(cstr_args)))).
 { intro w. rw PCUICCtxInst.subst_telescope_empty PCUICUnivSubstitutionConv.subst_instance_app
     -!PCUICUnivSubst.rev_subst_instance. apply split_tel. }
 destruct (PCUICConstructorObserver.constructor_at_parameterized_family (wfΣ := wfΣ) declared typed) as [_ [countL famL]].
 destruct (PCUICConstructorObserver.constructor_at_parameterized_family (wfΣ := wfΣ) declared' common_typed) as [_ [countR famR]].
 pose proof (ctxL := PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing wfΣ declared typed).
 pose proof (ctxR := PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing wfΣ declared' common_typed).
 pose proof (localL := conv_boundary_cstr_telescope (wfΣ := wfΣ) (typing_wf_local typed) declared consistent).
 pose proof (localR := conv_boundary_cstr_telescope (wfΣ := wfΣ) (typing_wf_local own) declared' consistent').
 (* the parameters are related by the chain of the two family types *)
 pose proof (sortL := conv_boundary_cstr_type_sorting (wfΣ := wfΣ) (typing_wf_local typed) declared consistent ctxL).
 pose proof (sortR := conv_boundary_cstr_type_sorting (wfΣ := wfΣ) (typing_wf_local common_typed) declared' consistent' ctxR).
 unfold cstr_node_type in sortL, sortR. rw npars in sortL sortR.
 pose proof (chain := PCUICConversionChain.chain_trans
   (PCUICAnnotatedTypingUnique.typing_unique wfΣ Γ _ _ _ famL typed)
   (PCUICAnnotatedTypingUnique.typing_unique wfΣ Γ _ _ _ common_typed famR)).
 destruct (EC.ind_nodes_goal wfΣ hNorm hInj (proj1 declared) hv sortL sortR chain) as [_ goal0].
 unfold ind_declared_telescope, app_context in goal0. rw List.rev_app_distr in goal0.
 assert (lenL : #|firstn md.(ind_npars) args| = #|List.rev md.(ind_params)|).
 { rw countL List.length_rev -npars. exact lenP. }
 assert (lenR : #|firstn md.(ind_npars) args'| = #|List.rev md.(ind_params)|).
 { rw countR List.length_rev -npars. exact lenP. }
 pose proof (goalP := args_goal_app_prefix Γ inst inst' _ _ _ _ _ _ _ _ lenL lenR goal0).
 (* the walk *)
 assert (cover0 : NW.args_cover (Σ := Σ) Γ Δ inst inst' (fun bl br => bl = csize left /\ br = csize right)
   [] [] (List.rev md.(ind_params) ++ List.rev cd.(cstr_args)) args args').
 { intros bl br [-> ->]. split.
   - destruct (NW.deep_args_transport _ _ _ _ _ (tel inst) left) as [l' e]. exists n, l'.
     rw e. apply Nat.le_refl.
   - destruct (NW.deep_args_transport _ _ _ _ _ (tel inst') right) as [r' e]. exists m, r'.
     rw e. apply Nat.le_refl. }
 assert (cover : NW.args_cover (Σ := Σ) Γ Δ inst inst' (fun bl br => bl = csize left /\ br = csize right)
   [] [] (List.rev md.(ind_params) ++ List.rev cd.(cstr_args))
   (firstn md.(ind_npars) args ++ skipn md.(ind_npars) args)
   (firstn md.(ind_npars) args' ++ skipn md.(ind_npars) args')).
 { rw !firstn_skipn. exact cover0. }
 assert (inv : NW.walk_inv (Σ := Σ) Γ [] [] []).
 { intros j l e. destruct j; discriminate e. }
 assert (relL : template_movable_relevances inst (List.rev md.(ind_params))).
 { apply (template_movable_relevances_typed Γ).
   rw -PCUICUnivSubst.rev_subst_instance List.rev_involutive.
   unfold cstr_telescope in localL. rw app_context_assoc in localL.
   exact (wf_local_app_l _ _ _ localL). }
 assert (relR : template_movable_relevances inst' (List.rev md.(ind_params))).
 { apply (template_movable_relevances_typed Δ).
   rw -PCUICUnivSubst.rev_subst_instance List.rev_involutive.
   unfold cstr_telescope in localR. rw app_context_assoc in localR.
   exact (wf_local_app_l _ _ _ localR). }
 assert (fields : forall xs, ctx_inst (typing Σ) Γ (firstn md.(ind_npars) args ++ xs)
     (List.rev (cstr_telescope ind md cd inst)) ->
   ctx_inst (typing Σ) Γ xs
     (subst_telescope (List.rev (firstn md.(ind_npars) args)) 0 (List.rev cd.(cstr_args))@[inst])).
 { intros xs c. rw split_tel in c.
   assert (caL : context_assumptions (List.rev (subst_instance inst md.(ind_params))) =
     #|firstn md.(ind_npars) args|).
   { rw ca lenL !List.length_rev subst_instance_length. reflexivity. }
   destruct (PCUICCtxInst.ctx_inst_app_split caL c) as [s0 [ms c']].
   rw (PCUICFieldRetyping.make_context_subst_no_let _ _ _ _ (ca inst) ms) app_nil_r in c'.
   rw -PCUICUnivSubst.rev_subst_instance. exact c'. }
 set (Q := ∥ conv_ctx_inst (fun Ξ a b A => convSpec0 typing Σ Ξ a b A) Γ
   (skipn md.(ind_npars) args) (skipn md.(ind_npars) args')
   (subst_telescope (List.rev (firstn md.(ind_npars) args)) 0 (List.rev cd.(cstr_args))@[inst]) ∥).
 destruct (template_split_movable_prefix_walk Γ Δ inst inst' contexts _ _ bounded
   (List.rev md.(ind_params)) [] [] []
   (firstn md.(ind_npars) args) (firstn md.(ind_npars) args')
   (skipn md.(ind_npars) args) (skipn md.(ind_npars) args')
   (List.rev cd.(cstr_args))
   (subst_instance inst id.(ind_sort)) (subst_instance inst (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd))
   (subst_instance inst' id.(ind_sort)) (subst_instance inst' (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd))
   Q lenL lenR movP inv cover relL relR) as [answer [computed [correct shortcuts]]].
 { intros X Y cov.
   rw !List.rev_append_rev !app_nil_r in cov |- *.
   destruct (cov _ _ (conj eq_refl eq_refl)) as [[n' [wl hl]] [m' [wr hr]]].
   assert (wfP : forall Θ w, wf_local Σ (Θ ,,, cstr_telescope ind md cd w) ->
     wf_local Σ (Θ ,,, md.(ind_params)@[w] ,,, List.rev (List.rev cd.(cstr_args))@[w])).
   { intros Θ w h. rw -PCUICUnivSubst.rev_subst_instance List.rev_involutive.
     unfold cstr_telescope in h. rw app_context_assoc in h. exact h. }
   pose proof (ctxL0 := ctxL). rw split_tel in ctxL0.
   destruct (PCUICCtxInst.ctx_inst_app_inv ctxL0) as [dom _].
   rw ca !List.length_rev subst_instance_length -lenP npars in dom.
   destruct (PCUICCtxInst.conv_ctx_inst_subslet (wfΣ := wfΣ)
     (wf_local_app_l _ _ _ (wfP _ _ localL)) (PCUICCtxInst.conv_ctx_inst_refl_typed dom))
     as [_ [s0 [s1 [cs0 [cs1 sub]]]]].
   assert (es : forall s2, PCUICContextSubst.context_subst (md.(ind_params)@[inst]) (firstn md.(ind_npars) args) s2 ->
     s2 = List.rev (firstn md.(ind_npars) args)).
   { intros s2 cs. assert (mk : PCUICContextSubst.make_context_subst (List.rev (md.(ind_params)@[inst])) (firstn md.(ind_npars) args) [] = Some s2).
     { apply PCUICContextSubst.make_context_subst_spec_inv. rw List.rev_involutive. exact cs. }
     rw (PCUICFieldRetyping.make_context_subst_no_let _ _ _ _ (ca inst) mk) app_nil_r. reflexivity. }
   rw (es _ cs0) (es _ cs1) in sub.
   destruct (PCUICConstructorComparison.construct_field_alignment (sq wfΣ) (sq hInj) (sq hNorm)
     declared (sq typed) (sq common_typed)) as [[_ alignedT]].
   pose proof (ctxA := PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing wfΣ declared alignedT).
   pose proof (relF := template_split_telescope_relevances_subst
     (List.rev (firstn md.(ind_npars) args')) 0 _
     (template_split_telescope_relevances_typed (List.rev cd.(cstr_args))@[inst'] (Δ ,,, md.(ind_params)@[inst'])
       (wfP _ _ localR))).
   assert (boundW : csize wl + csize wr <= comparison_forest_size evidence.1).
   { unfold NW.csize in hl, hr. change (csize wl <= csize left) in hl.
     change (csize wr <= csize right) in hr. lia. }
   destruct (template_split_declared_prefix_agreement wfΣ hInj hNorm declarations Γ Δ contexts evidence earlier_values
     (List.rev cd.(cstr_args))@[inst] (md.(ind_params)@[inst])
     (List.rev (firstn md.(ind_npars) args)) (List.rev (firstn md.(ind_npars) args))
     _ _ n' m' _ wl wr
     (subst_instance inst id.(ind_sort))
     (lift #|List.rev (firstn md.(ind_npars) args)| #|(List.rev cd.(cstr_args))@[inst]| X)
     (subst_instance inst' id.(ind_sort)) Y
     (sq sub) (sq (wfP _ _ localL)) (sq (fields _ ctxA)) relF boundW)
     as [k0 [comp [corr shorts]]].
   rw template_split_subst_products_all (PCUICLiftSubst.simpl_subst_k _ _ _ _ eq_refl) in comp.
   exists k0. split; [exact comp|]. split; [exact corr|exact shorts]. }
 rw -!tel !List.rev_involutive !firstn_skipn in computed.
 eexists _, _, answer. split.
 - exact (template_split_infer_bare_constructor wfΣ translated (template_universes Σ) Γ ind k inst md id cd declared consistent).
 - split.
   + exact (template_split_infer_bare_constructor wfΣ translated (template_universes Σ) Δ ind k inst' md id cd declared' consistent').
   + split; [exact computed|].
     assert (ctxL' : ctx_inst (typing Σ) Γ (firstn md.(ind_npars) args ++ skipn md.(ind_npars) args)
       (List.rev (cstr_telescope ind md cd inst))) by (rw firstn_skipn; exact ctxL).
     split.
     * split.
       -- intro yes. destruct (proj1 correct yes) as [_ [q]]. apply sq.
          enough (h : conv_ctx_inst (fun Ξ a b A => convSpec0 typing Σ Ξ a b A) Γ
            (firstn md.(ind_npars) args ++ skipn md.(ind_npars) args)
            (firstn md.(ind_npars) args ++ skipn md.(ind_npars) args')
            (List.rev (cstr_telescope ind md cd inst))) by (rw firstn_skipn in h; exact h).
          refine (conv_ctx_inst_impl (PCUICNormalSound.conv_ctx_inst_of_conv_pairs wfΣ Γ _ _ _ ctxL' _) (fun _ _ _ d => d.1)).
          apply All2_app.
          ++ apply All2_refl. intros a T0 h. apply conv_Refl. exact h.
          ++ refine (All2_impl (conv_ctx_inst_All2 q) _). intros a b [A0 c] T0 h. exact (PCUICNormalSound.conversion_retype wfΣ c h).
       -- intros [full]. apply (proj2 correct). split; [exact (sq goalP)|].
          assert (full' : conv_ctx_inst (fun Ξ a b A => convSpec0 typing Σ Ξ a b A) Γ
            (firstn md.(ind_npars) args ++ skipn md.(ind_npars) args)
            (firstn md.(ind_npars) args ++ skipn md.(ind_npars) args')
            (List.rev (cstr_telescope ind md cd inst))) by (rw firstn_skipn; exact full).
          destruct (All2_app_inv _ _ _ _ _ _ _ eq_refl (conv_ctx_inst_All2 full')) as [_ rest].
          apply sq. refine (conv_ctx_inst_impl (PCUICNormalSound.conv_ctx_inst_of_conv_pairs wfΣ Γ _ _ _ (fields _ ctxL') _) (fun _ _ _ d => d.1)).
          refine (All2_impl rest _). intros a b [A0 c] T0 h. exact (PCUICNormalSound.conversion_retype wfΣ c h).
     * intro paired. apply shortcuts. rw !firstn_skipn. exact (All2_map_inv paired).
Qed.

End Nodes.

End Entries.
End TemplateConversionTwoContextsMovableEntries.
