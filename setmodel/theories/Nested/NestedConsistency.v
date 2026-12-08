(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUniformPositivity.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ConsistencySpec Consistency
  SupportedDec SupportedNestedSpec ModelRealizedEnvironment.

(** * Consistency with supported nested inductive types (statements)

    The target theorems of the nested set model (see "Finishing plan" in
    [NESTED_MODEL_HANDOFF.md]): an environment well formed for the uniform
    positivity criterion, whose inductives are [only_supported_nested] and
    without axioms, has no closed proof of [False].

    The construction of a realized model for an environment with a nested
    block (milestones M2-M6) is not done yet: it is the single field of
    [nested_model_obligations], a premise of the nested theorems below.
    Environments without nested block ([only_supported]) do not need it:
    the ordinary model of [ModelBlocks.v] is realized
    ([ordinary_realized_environment]), and the plain theorems at the end
    are derived from the same core without any obligation.

    Update (M7): [NestedEnvConsistency.v] proves the consistency theorems
    without obligation for environments passing the decidable check
    [mvp_env_okb] of [ModelNestedEnv.v]. *)

Definition uniform_positivity {cf : checker_flags} : PositivityCriterion :=
  uniform_comparison_positivity_criterion
    (@convSpec0 cf structural_guard_checker (@typing cf structural_guard_checker)).

(** The uniform criterion is stronger than the production one. *)
Lemma uniform_wf_ext_production {cf : checker_flags} (Σ : global_env_ext) :
  @wf_ext uniform_positivity cf structural_guard_checker Σ ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ.
Proof.
  intros [wfΣ udecl]. split; [|exact udecl].
  revert wfΣ. apply on_global_env_criterion_transfer.
  intros Σ' kn md positive.
  eapply Alli_impl; [exact positive|].
  intros i body constructors. eapply All_impl; [exact constructors|].
  exact (fun _ certificate => fst certificate).
Qed.

From MetaRocq.SetModel Require NestedCaptureCertificates.

(** M2 note (captures from certificates). The capture step of the pipeline,
    [NestedCopyCaptures.nested_capture_checked_block], is already total with
    no capture hypothesis (pruning always succeeds). What [nmo_model] needs
    in addition is that the computed captures are block free. For openings
    selected from the certificate of an owner-level field satisfying
    [rec_args_ok] (the [rel_block] discipline required by
    [nested_supported]), this is
    [NestedCaptureCertificates.nested_request_captures_block_free], which also
    shows agreement with the certificate's [nor_captures] ([rc_notin]) premise.
    The general prefix lemma is
    [NestedCaptureCertificates.capture_opening_prefix_block_free]. For any
    opening, children included,
    [NestedCaptureCertificates.capture_prune_block_free_of_unflagged] gives
    block-free captures under restriction R: the unflagged locals are closed
    under dependencies, and the roots avoid flagged locals, annotations
    included. [rc_notin] does not imply R.
    [NestedCaptureCertificatesTests.v] (annotation junk, dependency taint)
    shows this, so the obligation cannot yet be discharged without a fix;
    see the M2 entry of [NESTED_MODEL_HANDOFF.md]. *)

Module NestedConsistencyCore (Z : IZFU) (C : ChoiceOp Z).
Import Z.
Module Import R := ModelRealizedEnvironment.ModelRealizedEnvironment Z C.

(** What milestones M2-M6 discharge: a realized model of every axiom-free
    environment with a supported nested block, well formed for the uniform
    criterion. *)
Record nested_model_obligations {cf : checker_flags} : Type := {
  nmo_model : forall Σ : global_env_ext,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext uniform_positivity cf structural_guard_checker Σ ->
    only_supported_nested Σ.1 -> ~ only_supported Σ.1 -> axiom_free Σ.1 ->
    sigT (realized_env_model Σ.1) }.

(** A realized model, from the ordinary model when there is no nested block. *)
Definition realized_model_for {cf : checker_flags} (Σ : global_env_ext) :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 ->
  (only_supported Σ.1 + (~ only_supported Σ.1 -> sigT (realized_env_model Σ.1))) ->
  sigT (realized_env_model Σ.1).
Proof.
  destruct Σ as [[univs decls retro] φ]; cbn.
  intros hretro [hwf _] haf hcase.
  destruct (only_supportedP (mk_global_env univs decls retro)) as [plain|nested].
  - have hwf' := hwf. destruct hwf' as [[hu] hdecls].
    have no_em : false = true -> em_hyp := fun e => match diff_false_true e with end.
    have no_ac : false = true -> ac_hyp := fun e => match diff_false_true e with end.
    exists (genv_of decls). apply ordinary_realized_environment.
    exact (env_model_wf false false no_em no_ac univs retro decls hretro hu hdecls plain
             (axiom_free_safe_axioms_decls false false _ haf)).
  - destruct hcase as [plain|model]; [contradiction|exact (model nested)].
Defined.

Lemma realized_model_consistency {cf : checker_flags} (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 ->
  (only_supported Σ.1 + (~ only_supported Σ.1 -> sigT (realized_env_model Σ.1))) ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hretro hwf haf hcase hs ht.
  destruct (realized_model_for Σ hretro hwf haf hcase) as [g model].
  exact (realized_consistency Σ g model na s t hwf hs ht).
Qed.

Lemma realized_model_empty_inductive {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 ->
  (only_supported Σ.1 + (~ only_supported Σ.1 -> sigT (realized_env_model Σ.1))) ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof.
  intros hretro hwf haf hcase hd hc ht.
  destruct (realized_model_for Σ hretro hwf haf hcase) as [g model].
  exact (realized_empty_inductive Σ g model ind mdecl idecl u args t hwf hd hc ht).
Qed.

Section Nested.
Context {cf : checker_flags} (obligations : nested_model_obligations (cf:=cf)).

Theorem nested_consistency_gen (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext uniform_positivity cf structural_guard_checker Σ ->
  only_supported_nested Σ.1 -> axiom_free Σ.1 ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hretro hwf hsn haf.
  apply (realized_model_consistency Σ na s t hretro (uniform_wf_ext_production Σ hwf) haf).
  right. intros np. exact (obligations.(nmo_model) Σ hretro hwf hsn np haf).
Qed.

Theorem nested_empty_inductive (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext uniform_positivity cf structural_guard_checker Σ ->
  only_supported_nested Σ.1 -> axiom_free Σ.1 ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof.
  intros hretro hwf hsn haf.
  apply (realized_model_empty_inductive Σ ind u args t mdecl idecl hretro
           (uniform_wf_ext_production Σ hwf) haf).
  right. intros np. exact (obligations.(nmo_model) Σ hretro hwf hsn np haf).
Qed.
End Nested.

(** The plain theorems, from the same core and without obligation. *)
Theorem plain_consistency_gen {cf : checker_flags} (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  only_supported Σ.1 -> axiom_free Σ.1 ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hretro hwf plain haf. exact (realized_model_consistency Σ na s t hretro hwf haf (inl plain)).
Qed.

Theorem plain_empty_inductive {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  only_supported Σ.1 -> axiom_free Σ.1 ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof.
  intros hretro hwf plain haf.
  exact (realized_model_empty_inductive Σ ind u args t mdecl idecl hretro hwf haf (inl plain)).
Qed.

End NestedConsistencyCore.

(** The public statements, in any model [Z] of [IZFU]. *)
Module NestedConsistency (Z : IZFU).
Module ZC := NoChoice Z.
Module Import N := NestedConsistencyCore Z ZC.

Definition nested_sprop_consistency (O : nested_model_obligations (cf:=sprop_checker_flags)) Σ na t
  hretro hwf hsn haf ht :=
  nested_consistency_gen O Σ na sSProp t hretro hwf hsn haf eq_refl ht.

Definition nested_prop_consistency (O : nested_model_obligations (cf:=prop_checker_flags)) Σ na t
  hretro hwf hsn haf ht :=
  nested_consistency_gen O Σ na sProp t hretro hwf hsn haf eq_refl ht.

Definition nested_empty_inductive {cf : checker_flags} (O : nested_model_obligations (cf:=cf)) :=
  N.nested_empty_inductive O.

(** The theorems of [ConsistencySig], re-derived. *)
Module Plain : ConsistencySig.
Definition sprop_consistency Σ na t hretro hwf hni haf ht :=
  @plain_consistency_gen sprop_checker_flags Σ na sSProp t hretro hwf hni haf eq_refl ht.
Definition prop_consistency Σ na t hretro hwf hni haf ht :=
  @plain_consistency_gen prop_checker_flags Σ na sProp t hretro hwf hni haf eq_refl ht.
Definition empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl :=
  @plain_empty_inductive cf Σ ind u args t mdecl idecl.
End Plain.
End NestedConsistency.
