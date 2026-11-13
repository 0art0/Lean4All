(* Distributed under the terms of the MIT license. *)
(** Typed continuation composition for proposition-dependent arithmetic.
    Proof arguments are ordinary opaque source terms. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatChoice
 PCUICNatArithmetic PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICWeakeningTyp PCUICLiftSubst.

Definition arithmetic_proof_map_type P Q :=
 tProd arithmetic_proof_binder sSProp sSProp P (lift0 1 Q).
Definition arithmetic_proof_map_apply P Q f proof :=
 tApp arithmetic_proof_binder sSProp sSProp P (lift0 1 Q) f proof.
Definition arithmetic_continuation_compose key P Q f mapper :=
 tLambda arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key)
  (arithmetic_proof_apply key (lift0 1 Q) (lift0 1 f)
    (arithmetic_proof_map_apply (lift0 1 P) (lift0 1 Q) (lift0 1 mapper) (tRel 0))).

Lemma arithmetic_continuation_beta_syntax key P Q f mapper proof :
 (arithmetic_proof_apply key (lift0 1 Q) (lift0 1 f)
    (arithmetic_proof_map_apply (lift0 1 P) (lift0 1 Q) (lift0 1 mapper) (tRel 0))){0:=proof} =
 arithmetic_proof_apply key Q f (arithmetic_proof_map_apply P Q mapper proof).
Proof.
 unfold arithmetic_proof_apply, arithmetic_proof_map_apply.
 rewrite <- (PCUICLiftSubst.simpl_lift0 Q 1).
 cbn [subst1 subst literal_nat_type].
  rewrite !(PCUICLiftSubst.simpl_subst [proof] _ 0 0 (Nat.le_refl 0)).
 rewrite (PCUICLiftSubst.simpl_subst [proof] Q 1 1 (Nat.le_refl 1)).
 cbn [Nat.leb Nat.sub nth_error map literal_nat_type].
 rewrite !PCUICLiftSubst.lift0_p.
 rewrite Nat.sub_diag. cbn [nth_error].
 now rewrite PCUICLiftSubst.lift0_p.
Qed.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Lemma arithmetic_proof_domain Γ P : typing Σ Γ P (tSort sSProp) ->
 lift_typing typing Σ Γ (j_vass_s arithmetic_proof_binder P sSProp).
Proof.
 intro typed. split; [exact tt|]. exists sSProp. split; [exact typed|].
 constructor. split; reflexivity.
Qed.
Lemma arithmetic_proof_context Γ P : typing Σ Γ P (tSort sSProp) ->
 wf_local Σ (Γ ,, vass arithmetic_proof_binder sSProp P).
Proof.
 intro typed. constructor; [exact (typing_wf_local typed)|now apply arithmetic_proof_domain].
Qed.
Lemma arithmetic_continuation_sorted Γ P : typing Σ Γ P (tSort sSProp) ->
 typing Σ Γ (arithmetic_continuation_type key P) (tSort Sort.type1).
Proof.
 intro typed. unfold arithmetic_continuation_type.
 change (typing Σ Γ (tProd arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key))
  (tSort (Sort.sort_of_product sSProp Sort.type1))).
 apply type_Prod; [now apply arithmetic_proof_domain|].
 apply (literal_rule_type_typing _ key md view); [now apply arithmetic_proof_context|exact found].
Qed.
Lemma arithmetic_proof_application_typing Γ P f proof :
 typing Σ Γ P (tSort sSProp) ->
 typing Σ Γ f (arithmetic_continuation_type key P) -> typing Σ Γ proof P ->
 typing Σ Γ (arithmetic_proof_apply key P f proof) (literal_nat_type key).
Proof.
 intros sorted function argument.
 change (typing Σ Γ (arithmetic_proof_apply key P f proof) ((literal_nat_type key){0:=proof})).
 apply type_App; [now apply arithmetic_proof_domain| |exact function|exact argument].
 apply (literal_rule_type_typing _ key md view); [now apply arithmetic_proof_context|exact found].
Qed.
Lemma arithmetic_proof_map_typing Γ P Q mapper proof :
 typing Σ Γ P (tSort sSProp) -> typing Σ Γ Q (tSort sSProp) ->
 typing Σ Γ mapper (arithmetic_proof_map_type P Q) -> typing Σ Γ proof P ->
 typing Σ Γ (arithmetic_proof_map_apply P Q mapper proof) Q.
Proof.
 intros source target function argument.
 pose proof (weakening (gcc := gcc) Σ Γ [vass arithmetic_proof_binder sSProp P]
  Q (tSort sSProp) wfΣ (arithmetic_proof_context Γ P source) target) as lifted.
 pose proof (type_App Σ Γ mapper arithmetic_proof_binder P (lift0 1 Q) sSProp sSProp proof
  (arithmetic_proof_domain Γ P source) lifted function argument) as applied.
 change (typing Σ Γ (arithmetic_proof_map_apply P Q mapper proof) (subst [proof] 0 (lift0 (length [proof]+0) Q))) in applied.
 rw (PCUICLiftSubst.simpl_subst [proof] Q 0 0 (Nat.le_refl 0)) in applied.
 rw PCUICLiftSubst.lift0_p in applied. exact applied.
Qed.

Lemma arithmetic_continuation_body_typing Γ P Q f mapper :
 typing Σ Γ P (tSort sSProp) -> typing Σ Γ Q (tSort sSProp) ->
 typing Σ Γ f (arithmetic_continuation_type key Q) ->
 typing Σ Γ mapper (arithmetic_proof_map_type P Q) ->
 typing Σ (Γ ,, vass arithmetic_proof_binder sSProp P)
  (arithmetic_proof_apply key (lift0 1 Q) (lift0 1 f)
    (arithmetic_proof_map_apply (lift0 1 P) (lift0 1 Q) (lift0 1 mapper) (tRel 0)))
  (literal_nat_type key).
Proof.
 intros source target function transform.
 pose proof (arithmetic_proof_context Γ P source) as extended.
 pose proof (weakening (gcc := gcc) Σ Γ [vass arithmetic_proof_binder sSProp P]
  P (tSort sSProp) wfΣ extended source) as source_here.
 pose proof (weakening (gcc := gcc) Σ Γ [vass arithmetic_proof_binder sSProp P]
  Q (tSort sSProp) wfΣ extended target) as target_here.
 pose proof (weakening (gcc := gcc) Σ Γ [vass arithmetic_proof_binder sSProp P]
  f (arithmetic_continuation_type key Q) wfΣ extended function) as function_here.
 pose proof (weakening (gcc := gcc) Σ Γ [vass arithmetic_proof_binder sSProp P]
  mapper (arithmetic_proof_map_type P Q) wfΣ extended transform) as mapper_here.
 cbn [arithmetic_continuation_type arithmetic_proof_map_type lift] in function_here,mapper_here.
 rewrite !PCUICLiftSubst.simpl_lift in mapper_here; try lia.
 cbn [literal_nat_type lift] in function_here.
 eapply arithmetic_proof_application_typing; [exact target_here|exact function_here|].
 eapply arithmetic_proof_map_typing; [exact source_here|exact target_here| |].
 - unfold arithmetic_proof_map_type.
     rewrite <- (PCUICLiftSubst.simpl_lift0 Q 1). exact mapper_here.
 -
   exact (type_Rel Σ _ 0 (vass arithmetic_proof_binder sSProp P) extended eq_refl).

Qed.

Lemma arithmetic_continuation_composition_typing Γ P Q f mapper :
 typing Σ Γ P (tSort sSProp) -> typing Σ Γ Q (tSort sSProp) ->
 typing Σ Γ f (arithmetic_continuation_type key Q) ->
 typing Σ Γ mapper (arithmetic_proof_map_type P Q) ->
 typing Σ Γ (arithmetic_continuation_compose key P Q f mapper)
   (arithmetic_continuation_type key P).
Proof.
 intros source target function transform.
 unfold arithmetic_continuation_compose. apply type_Lambda.
 - now apply arithmetic_proof_domain.
 - exact (literal_rule_type_typing _ key md view (arithmetic_proof_context Γ P source) found).
 - now apply arithmetic_continuation_body_typing.
Qed.

Lemma arithmetic_continuation_composition_conversion Γ P Q f mapper proof :
 typing Σ Γ P (tSort sSProp) -> typing Σ Γ Q (tSort sSProp) ->
 typing Σ Γ f (arithmetic_continuation_type key Q) ->
 typing Σ Γ mapper (arithmetic_proof_map_type P Q) -> typing Σ Γ proof P ->
 convSpec0 typing Σ Γ
  (arithmetic_proof_apply key P (arithmetic_continuation_compose key P Q f mapper) proof)
  (arithmetic_proof_apply key Q f (arithmetic_proof_map_apply P Q mapper proof))
  (literal_nat_type key).
Proof.
 intros source target function transform argument.
 rewrite <- (arithmetic_continuation_beta_syntax key P Q f mapper proof).
 unfold arithmetic_proof_apply at 1. unfold arithmetic_continuation_compose.
 change (convSpec0 typing Σ Γ
  (tApp arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key)
   (tLambda arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key)
    (arithmetic_proof_apply key (lift0 1 Q) (lift0 1 f)
      (arithmetic_proof_map_apply (lift0 1 P) (lift0 1 Q) (lift0 1 mapper) (tRel 0)))) proof)
  ((arithmetic_proof_apply key (lift0 1 Q) (lift0 1 f)
      (arithmetic_proof_map_apply (lift0 1 P) (lift0 1 Q) (lift0 1 mapper) (tRel 0))){0:=proof})
  ((literal_nat_type key){0:=proof})).
 apply conv_beta.
 - now apply arithmetic_proof_domain.
 - exact (literal_rule_type_typing _ key md view (arithmetic_proof_context Γ P source) found).
 - now apply arithmetic_continuation_body_typing.
 - exact argument.
 - now apply arithmetic_continuation_composition_typing.
Qed.

End Typing.
