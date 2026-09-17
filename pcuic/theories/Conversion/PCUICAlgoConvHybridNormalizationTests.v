(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICSubslet
  PCUICCumulativitySpec PCUICTyping PCUICRecordEta
  PCUICNormalReduction PCUICNormalReductionSound PCUICNormalSpine
  PCUICAlgoConvHybrid PCUICAlgoConvHybridNormalization PCUICNormal.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section ReductionExamples.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ} (hTest : IrrelevantCaseTestConsistent Σ).

(** In contrast to subject reduction, this route uses the contractum typing
    that the algorithm already carries. No beta or product-path premise is
    needed, even at an arbitrary assigned type. *)
Example normalized_typed_beta_is_sound Γ na A b a T :
  typing Σ Γ (tApp (tLambda na A b) a) T ->
  typing Σ Γ (b {0 := a}) T ->
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na A b) a) (b {0 := a}) T.
Proof.
  intros ht hu. eapply deep_whred_typed_sound; [exact hTest|exact ht|exact hu|].
  eapply dn_red_step; [apply dn_beta|apply dn_red_refl].
Qed.

(** A successful irrelevant test can be justified at any common assigned
    type of its endpoints. The guard comparison and case-index transport
    theorems are not supplied to this proof. *)
Example normalized_typed_irrelevant_case_is_sound Γ ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) nl nr T :
  typing Σ Γ (tCase ci p c brs) T -> typing Σ Γ (ic_reduct d) T ->
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  normal_form_eqb Σ nl nr = true ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (ic_reduct d) T.
Proof.
  intros ht hu hl hr he.
  eapply deep_whred_typed_sound; [exact hTest|exact ht|exact hu|].
  eapply dn_red_step; [exact (dn_iota_irrel Σ Γ ci p c brs d nl nr hl hr he)|].
  apply dn_red_refl.
Qed.

(** This checks the complete parameter list of the new Cumul assembly:
    normalization, test consistency, the two record declarations, and the
    retyping of a match's scrutinee comparison. *)
Example algorithmic_cumul_sound_from_normalization
    (hParams : @ctor_param_telescope cf Σ) (hProjs : @record_proj_telescope cf Σ)
    (hRetype : PCUICAlgoConvHybridSound.SpecRetypeStatement Σ)
    Γ t u A :
  hybrid_conv_check Σ Γ Cumul t u A -> cumulSpec0 typing Σ Γ Cumul t u A.
Proof.
  exact (hybrid_sound_from_normalization hTest hParams hProjs hRetype Γ Cumul t u A).
Qed.
End ReductionExamples.

Section TelescopeExamples.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The parameter's domain refers to a preceding let-bound type alias.
    Reading the deep spine recovers its typing after expanding the alias. *)
Example deep_parameter_spine_through_alias Γ na nb A a n nA s :
  deep_normal Σ Γ a n A nA s ->
  deep_type Σ (Γ ,, vass nb A) (tSort s) (nfSort s) (Sort.super s) ->
  subslet Σ Γ [a]
    (smash_context [] [vass nb (tRel 0); vdef na A (tSort s)]).
Proof.
  intros ha hs.
  eapply (deep_spine_subslet [vass nb (tRel 0); vdef na A (tSort s)]
    (B := tSort s) (args := [a]) (ns := nfCons (nfArg nb.(binder_relevance) nA (nfSort s) n) nfNil) (B' := tSort s)).
  - reflexivity.
  - cbn. apply dn_spine_let.
    change (normal_derivation Σ
      (nj_spine Γ (tProd nb (lift0 0 A) (tSort s)) [a] (nfCons (nfArg nb.(binder_relevance) nA (nfSort s) n) nfNil) (tSort s))).
    rewrite lift0_id. eapply dn_spine_cons; [exact ha|exact hs|].
    apply dn_spine_nil.
Qed.
End TelescopeExamples.
