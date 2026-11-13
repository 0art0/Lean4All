(* Distributed under the terms of the MIT license. *)
(** Typed annotation bounds for movable entries. The domain annotation of
    an erased family is retained by an earlier sort argument. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEraseAnnotations
  PCUICGuardSpecification PCUICPrimitiveFree PCUICWfUniverses PCUICConversionChain
  PCUICLiftTower PCUICAlphaAdmissible PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalCertificate
  PCUICNormalComplete PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction
  PCUICTowerNormal PCUICErasedMovable PCUICIndMovable PCUICChainCollapse.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionNodeWalk PCUICNestedPositivityCoreSize.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module NW := PCUICSafeConversionNodeWalk.
Local Abbreviation uc := PCUICEraseAnnotations.up_core.

Ltac nested_movable_refute_prim :=
 exfalso; match goal with
 | H : _ = prim_type _ _ |- _ =>
   first [rw prim_type_equation_1 in H | rw prim_type_equation_2 in H
     | rw prim_type_equation_3 in H | rw prim_type_equation_4 in H];
   cbn zeta in H; discriminate H
 | H : prim_type _ _ = _ |- _ =>
   first [rw prim_type_equation_1 in H | rw prim_type_equation_2 in H
     | rw prim_type_equation_3 in H | rw prim_type_equation_4 in H];
   cbn zeta in H; discriminate H
 end.

Section Bounds.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Definition nested_positive_precover Γ (pre s : list term) cost : Type :=
 forall j l, nth_error pre j = Some (tSort l) ->
 ∑ x nx sx, (nth_error s j = Some x) × C.deep_type Σ Γ x nx sx ×
   (nested_positive_size nx < cost).

Lemma nested_positive_sort_boundary {Γ k T} :
 typing Σ Γ (tSort k) T -> wf_local Σ Γ × wf_sort Σ k.
Proof. intro h. clear -h. depind h; first [split; assumption|eauto]. Qed.

Lemma nested_positive_tower_sort_size Γ T n s l
 (normal : C.deep_type Σ Γ T n s) (core : uc T = tSort l) :
 nested_positive_size n = 1.
Proof.
 pose proof (typed := C.deep_type_has_type Σ _ _ _ _ normal).
 destruct (up_core_typed typed) as [s0 typedCore]. rw core in typedCore.
 destruct (nested_positive_sort_boundary typedCore) as [wfΓ wfL].
 pose proof (sortTyped := type_Sort Σ Γ l wfΓ wfL).
 assert (sortNormal : C.deep_type Σ Γ (tSort l) (nfSort l) (Sort.super l)).
 { unfold C.deep_type. eapply C.dn_type_red.
   - eapply C.dn_red_type; [exact sortTyped|apply C.dn_red_refl|apply C.dn_whnf_sort|
       exact (conv_Refl _ _ _ _ _ sortTyped)].
   - eapply C.dn_type_sort; [exact sortTyped|apply normal_sort_eqb_refl]. }
 pose proof (ch := chain_to_core typed). rw core in ch.
 exact (nested_positive_chain_core_size wfΣ hInj hNorm hComparison
   Γ T (tSort l) n (nfSort l) s (Sort.super l) normal sortNormal ch).
Qed.

Lemma nested_positive_arity_normal_parts Γ g n T nA sT na a b D C l
 (normal : C.deep_normal Σ Γ g n T nA sT)
 (core : uc T = tProd na a b D C) (codCore : uc C = tSort l) :
 ∑ b' C' r nD nC nb,
   (uc C' = tSort l) × (n = nfLambda r a b' nD nC nb) ×
   C.deep_type Σ Γ D nD a ×
   C.deep_type Σ (Γ ,, vass na a D) C' nC b'.
Proof.
 unfold C.deep_normal in normal. revert core. depelim normal; intro core.
 2:{ exfalso. pose proof (C.deep_type_has_type Σ _ _ _ _ normal) as typed.
     pose proof (PCUICTowerNormal.tower_arity_not_sprop wfΣ hNorm hInj
       _ _ _ _ _ _ _ _ _ typed core codCore) as absurd. discriminate absurd. }
 pose proof normal1 as reducing. depelim reducing.
 destruct (PCUICTowerNormal.tower_prod_red _ _ _ _ _ _ _ _ reducing1 core)
   as [b' [C' [coreW codW]]].
 pose proof (PCUICTowerNormal.tower_prod_whnf _ _ _ _ _ _ _ reducing2 coreW) as same.
 subst A'. depelim normal2. depelim normal3; try contradiction.
 all: try nested_movable_refute_prim.
 exists sB, C', (binder_relevance na0), nA0, nB, nf.
 repeat split; try reflexivity; try assumption.
 now rw codW.
Qed.
Lemma nested_positive_entry_advance Γ u pre s cost ty a nh nT S
 (hm : entry_movable pre ty = true)
 (cover : nested_positive_precover Γ pre s cost)
 (normal : C.deep_normal Σ Γ a nh (subst0 s (subst_instance u ty)) nT S) :
 nested_positive_precover Γ (PCUICEraseAnnotations.erase_annotations ty :: pre)
   (a :: s) (1 + cost + nested_positive_size (el_arg u ty nh)).
Proof.
 intros [|j] l e; cbn in e.
 - injection e as e.
   pose proof (sorted := C.deep_type_has_type Σ _ _ _ _
     (C.deep_normal_boundary Σ _ _ _ _ _ _ normal)).
   pose proof (core := PCUICErasedRaise.shape_sort wfΣ hNorm hInj sorted l e).
   pose proof (coreT := up_core_subst_inst_sort ty s 0 u l core).
   pose proof (headType := tower_sort_normal_is_type wfΣ hNorm hInj normal coreT).
   exists a, nh, (subst_instance_sort u l). split; [reflexivity|].
   split; [exact headType|]. unfold el_arg. rw core.
   cbn [nested_positive_size]. lia.
 - destruct (cover _ _ e) as [x [nx [sx [lookup [typed smaller]]]]].
   exists x, nx, sx. split; [exact lookup|]. split; [exact typed|lia].
Qed.

Lemma nested_positive_entry_rank Γ u pre s cost ty a nh nT S
 (hm : entry_movable pre ty = true)
 (cover : nested_positive_precover Γ pre s cost)
 (normal : C.deep_normal Σ Γ a nh (subst0 s (subst_instance u ty)) nT S) :
 nested_positive_size nh <= cost + nested_positive_size (el_arg u ty nh).
Proof.
 unfold el_arg. destruct (uc ty) eqn:core;
   cbn [nested_positive_size]; try lia.
 match goal with core : uc ty = tProd ?na ?da ?db ?D ?C |- _ =>
   destruct (uc D) eqn:domCore; cbn [nested_positive_size]; try lia;
   destruct (uc C) eqn:codCore; cbn [nested_positive_size]; try lia
 end.
 lazymatch goal with
 | core : uc ty = tProd ?na ?da ?db ?D ?C,
   domCore : uc ?D = tRel ?j, codCore : uc ?C = tSort ?l |- _ =>
   destruct (NW.kind_arity_erased core domCore codCore)
     as [en [ea [eb erased]]];
   assert (prior : exists l0, nth_error pre j = Some (tSort l0)) by
     (unfold entry_movable in hm; rw erased in hm;
      destruct (nth_error pre j) as [[]|] eqn:lookup; try discriminate hm;
      eexists; reflexivity);
   destruct prior as [l0 prior];
   destruct (cover _ _ prior) as [x [nx [sx [lookup [typeX smallX]]]]];
   pose proof (coreT := up_core_subst_inst_prod ty s 0 u _ _ _ _ _ core);
   pose proof (coreC := up_core_subst_inst_sort C s 1 u l codCore);
   destruct (nested_positive_arity_normal_parts _ _ _ _ _ _ _ _ _ _ _ _
      normal coreT coreC)
     as [db' [C' [r [nD [nC [nb [coreC' [shape [typeD typeC]]]]]]]]];
   pose proof (typedD := C.deep_type_has_type Σ _ _ _ _ typeD);
   pose proof (domainChain := NW.tower_domain_chain s u x _
     domCore lookup typedD);
   pose proof (domainSizes := nested_positive_chain_core_size wfΣ hInj hNorm hComparison
     _ _ _ _ _ _ _ typeD typeX domainChain);
   pose proof (codSize := nested_positive_tower_sort_size _ _ _ _ _ typeC coreC');
   rw shape; cbn [nested_positive_size]; lia
 end.
Qed.
End Bounds.
