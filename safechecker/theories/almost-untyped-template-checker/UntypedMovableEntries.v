(* Distributed under the terms of the MIT license. *)
(** Entry dispatch for the almost untyped walk of a movable telescope. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICAnnotatedCumulTyping PCUICConversionBoundary
  PCUICAnnotatedTypingBoundary PCUICConversionChain PCUICLiftTower PCUICAlphaAdmissible
  PCUICWfUniverses PCUICEraseAnnotations.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalComplete PCUICTowerNormal
  PCUICIndMovable PCUICChainCollapse.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionElChains PCUICSafeConversionNodeWalk
  TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSimulations.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCoreSize.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedSource UntypedCompleteness UntypedMovableCompleteness UntypedMovableArityJoin.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module EC := PCUICSafeConversionElChains.
Module NW := PCUICSafeConversionNodeWalk.

Section Entries.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}.
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Context {engine : untyped_execution declarations universes}
 {engine_correct : untyped_execution_correct (Σ := Σ) (declarations := declarations)}.
Local Abbreviation body := (@execution_step declarations universes backend engine).
Local Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

Lemma movable_sort_entry_compare bound
 (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
 Γ f g T T' U U' k k' n nT
 (normal : C.deep_normal Σ Γ f n T nT U)
 (typedR : typing Σ Γ g T') (sortedR : typing Σ Γ T' (tSort U'))
 (coreL : up_core T = tSort k) (coreR : up_core T' = tSort k')
 (lower : nf_core_size n < bound) :
 exists answer, orec_returns body (Untyped.conv (trans_local Γ) (trans f) (trans g)) (Some answer) /\
   (answer = true -> ∥ Chain Σ Γ f g ∥) /\
   (∥ Chain Σ Γ f g ∥ -> answer = true).
Proof.
 pose proof (typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ normal).
 pose proof (sortedL := C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ normal)).
 pose proof (lowL := tower_lower sortedL typedL).
 pose proof (lowR := tower_lower sortedR typedR).
 rw coreL in lowL. rw coreR in lowR.
 pose proof (sortL := type_Sort Σ Γ k (typing_wf_local lowL) (typing_wf_sort wfΣ lowL)).
 pose proof (sortR := type_Sort Σ Γ k' (typing_wf_local lowR) (typing_wf_sort wfΣ lowR)).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ f (tSort k) (Sort.super k) lowL sortL)
   as [nK [m concrete]].
 pose proof (same := movable_retyped_core_size wfΣ hInj hNorm hComparison
   _ _ _ _ _ _ _ _ _ _ normal concrete).
 destruct (ih (utask_values Γ f g (tSort k) (tSort k') (Sort.super k) (Sort.super k') m nK concrete)
   ltac:(cbn [task_size]; lia) lowL lowR sortL sortR ltac:(right; exists k, k'; split; reflexivity))
   as [answer [run [sound complete]]].
 exists answer. split; [econstructor; [exact run|constructor]|]. split.
 - intro accepted. exact (sound accepted _ _ lowL lowR
     ltac:(left; right; exists k, k'; split; reflexivity)).
 - intro chain. apply complete. right.
   exists k, k'. exact (lowL, (lowR, chain)).
Qed.

Lemma movable_other_entry_compare bound
 (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
 Γ f g T U n nT
 (normal : C.deep_normal Σ Γ f n T nT U)
 (typedR : typing Σ Γ g T) (lower : nf_core_size n < bound) :
 exists answer, orec_returns body (Untyped.conv (trans_local Γ) (trans f) (trans g)) (Some answer) /\
   (∥ convSpec0 typing Σ Γ f g T ∥ -> answer = true).
Proof.
 pose proof (typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ normal).
 pose proof (sorted := C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ normal)).
 destruct (ih (utask_values Γ f g T T U U n nT normal) lower
   typedL typedR sorted sorted (inl (chain_nil _ _ _))) as [answer [run [_ complete]]].
 exists answer. split; [econstructor; [exact run|constructor]|].
 intros [converted]. apply complete. left. exact (conversion_join wfΣ converted).
Qed.
(** The declaration determines the comparison used for an entry. Only
    sort entries extend the invariant with a new chain of argument types. *)
Lemma untyped_movable_entry bound
 (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
 Γ pre s s' u u' (d : context_decl) tel f g n nT n' nT'
 (hm : entry_movable pre (decl_type d) = true)
 (mov : movable_tel pre (d :: tel) = true)
 (inv : NW.walk_inv (Σ := Σ) Γ pre s s')
 (normalL : C.deep_normal Σ Γ f n (subst0 s (decl_type d)@[u]) nT
    (subst_instance_sort u (decl_sort d)))
 (normalR : C.deep_normal Σ Γ g n' (subst0 s' (decl_type d)@[u']) nT'
    (subst_instance_sort u' (decl_sort d)))
 (lower : nf_core_size n < bound) :
 exists answer, orec_returns body (Untyped.conv (trans_local Γ) (trans f) (trans g)) (Some answer) /\
   (answer = true -> NW.walk_inv (Σ := Σ) Γ
     (erase_annotations (decl_type d) :: pre) (f :: s) (g :: s')) /\
   (∥ EC.entry_goal (Σ := Σ) Γ u u' s s' (decl_type d) f g ∥ -> answer = true).
Proof.
 pose proof (typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ normalL).
 pose proof (typedR := C.deep_normal_soundness Σ _ _ _ _ _ _ normalR).
 pose proof (sortedL := C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ normalL)).
 pose proof (sortedR := C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ normalR)).
 pose proof (contexts := sq (EC.ctx_moves_refl (typing_wf_local typedL))).
 let B := constr:(fun bl br : nat => NW.csize normalL < bl /\ NW.csize normalR < br) in
 pose (sizes := B).
 assert (inhab : exists bl br, sizes bl br).
 { exists (S (NW.csize normalL)), (S (NW.csize normalR)). unfold sizes. lia. }
 assert (cover : NW.entry_cover (Σ := Σ) Γ Γ sizes f g
   (subst0 s (decl_type d)@[u]) (subst0 s' (decl_type d)@[u'])
   (subst_instance_sort u (decl_sort d)) (subst_instance_sort u' (decl_sort d))).
 { intros bl br [left right]. split.
   - exists n, nT, (C.deep_normal_boundary Σ _ _ _ _ _ _ normalL), normalL. exact left.
   - exists n', nT', (C.deep_normal_boundary Σ _ _ _ _ _ _ normalR), normalR. exact right. }
 destruct (NW.entry_kind (decl_type d))
   as [[[l e]|[na [a [b [D [C [j [l [e [eD eC]]]]]]]]]]|other].
 - pose proof (coreL := up_core_subst_inst_sort _ s 0 u _ e).
   pose proof (coreR := up_core_subst_inst_sort _ s' 0 u' _ e).
   destruct (movable_sort_entry_compare bound ih Γ f g _ _ _ _ _ _ _ _
     normalL typedR sortedR coreL coreR lower) as [answer [run [sound complete]]].
   exists answer. split; [exact run|]. split.
   + intro accepted. rw (NW.kind_sort_erased e).
     exact (NW.walk_inv_sort Γ inv (sound accepted)).
   + intros [goal]. apply complete. apply sq.
     pose proof (lowL := tower_lower sortedL typedL). rw coreL in lowL.
     exact (EC.entry_goal_sort_inv e goal lowL).
 - destruct (NW.walk_arity_domains (sq wfΣ) Γ Γ u u' contexts sizes inhab
     mov inv e eD eC cover) as [[domains] [boundL boundR]].
   pose proof (productL := up_core_subst_inst_prod _ s 0 u _ _ _ _ _ e).
   pose proof (productR := up_core_subst_inst_prod _ s' 0 u' _ _ _ _ _ e).
   rw (tower_sort_subst C l u s 1 eC) in productL.
   rw (tower_sort_subst C l u' s' 1 eC) in productR.
   pose proof (codomainL := tower_sort_core C l u eC).
   pose proof (codomainR := tower_sort_core C l u' eC).
   pose proof (concreteL := movable_arity_concrete wfΣ hInj hNorm
     _ _ _ _ _ _ _ _ _ _ typedL sortedL productL codomainL).
   pose proof (concreteR := movable_arity_concrete wfΣ hInj hNorm
     _ _ _ _ _ _ _ _ _ _ typedR sortedR productR codomainR).
   destruct (annotated_typing_boundary concreteL) as [sP sortedP].
   destruct (annotated_typing_boundary concreteR) as [sP' sortedP'].
   destruct (inversion_tProd sortedP) as [domain codomain].
   destruct (inversion_tProd sortedP') as [domain' codomain'].
   destruct (movable_instance_sort_upper l u u'
     (movable_sort_boundary codomain).2 (movable_sort_boundary codomain').2)
     as [K [upper [belowL belowR]]].
   destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ f _ sP concreteL sortedP)
     as [nP [m concrete]].
   pose proof (same := movable_retyped_core_size wfΣ hInj hNorm hComparison
     _ _ _ _ _ _ _ _ _ _ normalL concrete).
   pose proof (nonproof := tower_arity_not_sprop wfΣ hNorm hInj
     _ _ _ _ _ _ _ _ _ sortedP eq_refl eq_refl).
   destruct (movable_final_raised_compare wfΣ hInj hHeads hNorm hComparison
     bound ih Γ f g _ _ _ _ _ _ _ K m nP sP concrete nonproof concreteR domains
     upper belowL belowR ltac:(lia)) as [answer [run complete]].
   exists answer. split; [exact run|]. split.
   + intro accepted. apply NW.walk_inv_other; [|exact inv].
     destruct (NW.kind_arity_erased e eD eC) as [n0 [a0 [b0 erased]]]. rw erased. discriminate.
   + intros [goal]. apply complete.
     pose proof (typedP := tower_lower sortedL typedL). rw productL in typedP.
     destruct (up_core_typed sortedL) as [sP0 sortP0]. rw productL in sortP0.
     pose proof (old := EC.entry_goal_arity_inv wfΣ e eD eC boundL boundR sortP0 typedP goal).
     pose proof (bodies := movable_arity_body_concrete wfΣ hInj hNorm
       _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ typedL sortedL typedR sortedR
       productL codomainL productR codomainR domains old).
     exact (movable_final_arity_raise_join wfΣ hInj hNorm hComparison
       _ _ _ _ _ _ _ _ _ _ K concreteL concreteR domains upper belowL belowR bodies).
 - destruct (NW.other_retype (sq wfΣ) (sq hNorm) (sq hInj) Γ Γ u u' contexts
     hm other inv (sq sortedL) (sq sortedR) (sq typedR)) as [common].
   destruct (movable_other_entry_compare bound ih Γ f g _ _ _ _ normalL common lower)
     as [answer [run complete]].
   exists answer. split; [exact run|]. split.
   + intro accepted. apply NW.walk_inv_other; [|exact inv].
     exact (NW.other_not_sort (sq wfΣ) (sq hNorm) (sq hInj) Γ u other (sq sortedL)).
   + intros [goal]. apply complete. apply sq.
     exact (EC.entry_goal_other_inv other goal typedL).
Qed.
End Entries.
