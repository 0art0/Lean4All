(* Distributed under the terms of the MIT license. *)
(** The accepted neutral-projection regression admits semantic factorization,
    even though no block-free mask of its raw captured context exists.

    This verifies factorization and the observation bound for this concrete
    container. It is not the general source/copy model-extension theorem. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelInductive ModelNestedObservedFamily NestedGenericMaterialCapturesTests NestedUnaryObservations.
From Stdlib Require Import ssreflect.
Module ModelNestedProjectionCaptureTests (Import Z : IZFU).
Module Import M := ModelInductive.ModelInductive Z.
Module O := ModelNestedObservedFamily.ModelNestedObservedFamily Z.
Import L.
Definition code_observation c := dnth 0 (psnd c).
Definition family_observation_view : unary_observation_view ngp_family_body.
Proof.
 let computed := eval vm_compute in (unary_observation_extract ngp_family_body) in
 lazymatch computed with Some ?view => exact view end.
Defined.
Definition capsule_observation_view : first_sort_observation_view ngp_capsule_record.
Proof.
 let computed := eval vm_compute in (first_sort_observation_extract ngp_capsule_record) in
 lazymatch computed with Some ?view => exact view end.
Defined.
Lemma family_computed_observation g v A c :
 unary_observation g ngp_family_block ngp_family_body family_observation_view [] v [A;c] ≡
 code_observation c.
Proof. reflexivity. Qed.
Lemma family_payload_independent g v A B c d :
 code_observation c ≡ code_observation d ->
 ind_sem g ngp_family_block ngp_family_body [] v [A;c] ≡
 ind_sem g ngp_family_block ngp_family_body [] v [B;d].
Proof.
 intro same. apply (unary_observation_factorization
  g ngp_family_block ngp_family_body family_observation_view [] v [A;c]
  g ngp_family_block ngp_family_body family_observation_view [] v [B;d]);
  [reflexivity|reflexivity|exact same].
Qed.
Lemma code_observation_constructor tag code rest :
 code_observation ⟨tag; enc (code::rest)⟩ ≡ code.
Proof.
 unfold code_observation. cbn [dnth].
 refine (trans (fequal pfst (psnd_pair _ _)) _). apply pfst_pair.
Qed.
Definition family_by_code g v code :=
 ind_sem g ngp_family_block ngp_family_body [] v
   [∅;⟨tag 0;enc [code;∅]⟩].
Lemma family_factors_through_code g v A c :
 ind_sem g ngp_family_block ngp_family_body [] v [A;c] ≡
 family_by_code g v (code_observation c).
Proof.
 apply family_payload_independent. apply sym. apply code_observation_constructor.
Qed.
Lemma observed_code_small g v A c :
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [A] ->
 code_observation c ∈ interp_sort v Universes.Sort.type0.
Proof.
 exact (first_sort_projection_bound g ngp_capsule_block ngp_capsule_record
   capsule_observation_view [] v [A] c eq_refl).
Qed.
(** Exact source values, with no abstraction or generated-typing premise. *)
Lemma family_exact_values g v A c x :
 x ∈ ind_sem g ngp_family_block ngp_family_body [] v [A;c] ↔
 (∃ a ∈ code_observation c, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 exact (unary_observation_values g ngp_family_block ngp_family_body
   family_observation_view [] v [A;c] x eq_refl).
Qed.
Theorem observed_fibre_realizes_source g v A c :
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [A] ->
 ind_sem g ngp_family_block ngp_family_body [] v [A;c] ≡
 O.observed_family 0 (code_observation c).
Proof.
 intro capsule. apply ZFext; intros x member.
 - apply (sndS (O.observed_family_values _ _ _)).
   split; [exact (observed_code_small _ _ _ _ capsule)|].
   exact (fstS (family_exact_values _ _ _ _ _) member).
 - apply (sndS (family_exact_values _ _ _ _ _)).
   exact (sndS (fstS (O.observed_family_values _ _ _) member)).
Qed.
Theorem observed_source_family_small g v A c :
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [A] ->
 ind_sem g ngp_family_block ngp_family_body [] v [A;c] ∈ 𝕍 0.
Proof.
 intro capsule. refine (transpS (fun family => family ∈ 𝕍 0)
   (sym (observed_fibre_realizes_source _ _ _ _ capsule)) _).
 apply O.observed_family_small. exact (observed_code_small _ _ _ _ capsule).
Qed.
Theorem source_observed_elimination g v A c (B : ZFSet -> ZFSet) branch :
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [A] ->
 (forall a, a ∈ code_observation c -> branch a ∈ B ⟨tag 0;enc [a]⟩) ->
 forall value, value ∈ ind_sem g ngp_family_block ngp_family_body [] v [A;c] ->
 O.observed_case branch value ∈ B value.
Proof.
 intros capsule step value present.
 apply (O.observed_dependent_elimination 0 (code_observation c) B branch step).
 exact (transpS (fun family => value ∈ family)
   (observed_fibre_realizes_source _ _ _ _ capsule) present).
Qed.
Lemma source_constructor_value v A c a :
 ctor_sem ngp_family_block ngp_family_body 0 [] v [A;c;a] ≡
 O.observed_value (code_observation c) 0 a (fun _ _ => ∅).
Proof.
 exact (unary_observation_constructor ngp_family_block ngp_family_body
   family_observation_view [] v [A;c] a eq_refl).
Qed.
Lemma source_branch_observation g v A c value :
 branch_sem g ngp_family_block ngp_family_body 0 [] v [A;c] value ≡
 [code_observation value].
Proof.
 exact (unary_observation_branch g ngp_family_block ngp_family_body
   family_observation_view [] v [A;c] value).
Qed.
Definition family_case_sem g v A c (branch : ZFSet -> ZFSet) value :=
 case_sel value [branch (nth 0
   (branch_sem g ngp_family_block ngp_family_body 0 [] v [A;c] value) ∅)].
Lemma source_case_is_observed g v A c branch value :
 value ∈ ind_sem g ngp_family_block ngp_family_body [] v [A;c] ->
 family_case_sem g v A c branch value ≡ O.observed_case branch value.
Proof.
 intro member. exact (unary_observation_case_correct g ngp_family_block
   ngp_family_body family_observation_view [] v [A;c] branch value eq_refl member).
Qed.
Theorem source_case_dependent_elimination g v A c (B : ZFSet -> ZFSet) branch :
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [A] ->
 (forall a, a ∈ code_observation c -> branch a ∈ B ⟨tag 0;enc [a]⟩) ->
 forall value, value ∈ ind_sem g ngp_family_block ngp_family_body [] v [A;c] ->
 family_case_sem g v A c branch value ∈ B value.
Proof.
 intros capsule step value member.
 exact (transpS (fun result => result ∈ B value)
   (sym (source_case_is_observed _ _ _ _ _ _ member))
   (source_observed_elimination _ _ _ _ _ _ capsule step _ member)).
Qed.
End ModelNestedProjectionCaptureTests.
