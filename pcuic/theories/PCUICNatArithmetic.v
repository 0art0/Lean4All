(* Distributed under the terms of the MIT license. *)
(** Typed applications used by arithmetic equation validation. The function
    is an actual typed term; its name supplies no arithmetic equation. *)
From Stdlib Require Import NArith ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit NatArithmetic.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatLiteralShape
 PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICWfUniverses PCUICLiftSubst
 PCUICAnnotatedCumulTyping PCUICSubstitution PCUICConversionBoundary PCUICClosedTyp
 PCUICInstTyp PCUICInstConv PCUICInstDef PCUICSigmaCalculus PCUICWeakeningTyp.

Definition arithmetic_binder : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition arithmetic_unary_type key :=
 tProd arithmetic_binder Sort.type1 Sort.type1 (literal_nat_type key) (literal_nat_type key).
Definition arithmetic_binary_type key :=
 tProd arithmetic_binder Sort.type1 Sort.type1 (literal_nat_type key) (arithmetic_unary_type key).
Definition arithmetic_apply key result f a :=
 tApp arithmetic_binder Sort.type1 Sort.type1 (literal_nat_type key) result f a.
Definition arithmetic_call key f a b :=
 arithmetic_apply key (literal_nat_type key)
  (arithmetic_apply key (arithmetic_unary_type key) f a) b.

Definition arithmetic_two_context key : context :=
 [vass arithmetic_binder Sort.type1 (literal_nat_type key);
  vass arithmetic_binder Sort.type1 (literal_nat_type key)].
Definition arithmetic_two_subst (a b : term) (n : nat) : term :=
 match n with O => b | S O => a | S (S n) => tRel n end.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Lemma arithmetic_domain Γ : wf_local Σ Γ ->
 lift_typing typing Σ Γ (j_vass_s arithmetic_binder (literal_nat_type key) Sort.type1).
Proof.
 intro local. split; [exact tt|]. exists Sort.type1. split.
 - exact (literal_rule_type_typing Γ key md view local found).
 - constructor. split; reflexivity.
Qed.

Lemma arithmetic_context Γ : wf_local Σ Γ ->
 wf_local Σ (Γ ,, vass arithmetic_binder Sort.type1 (literal_nat_type key)).
Proof. intro local. constructor; [exact local|now apply arithmetic_domain]. Qed.

Lemma arithmetic_unary_type_sorted Γ : wf_local Σ Γ ->
 Σ ⨾ Γ ⊢ arithmetic_unary_type key : tSort Sort.type1.
Proof.
 intro local. replace (tSort Sort.type1) with (tSort (Sort.sort_of_product Sort.type1 Sort.type1))
   by (rewrite sort_of_product_idem; reflexivity).
 apply type_Prod; [now apply arithmetic_domain|].
 apply (literal_rule_type_typing _ key md view); [now apply arithmetic_context|exact found].
Qed.

Lemma arithmetic_binary_type_sorted Γ : wf_local Σ Γ ->
 Σ ⨾ Γ ⊢ arithmetic_binary_type key : tSort Sort.type1.
Proof.
 intro local. replace (tSort Sort.type1) with (tSort (Sort.sort_of_product Sort.type1 Sort.type1))
   by (rewrite sort_of_product_idem; reflexivity).
 apply type_Prod; [now apply arithmetic_domain|].
 apply arithmetic_unary_type_sorted. now apply arithmetic_context.
Qed.

Lemma arithmetic_call_typing Γ f a b :
 Σ ⨾ Γ ⊢ f : arithmetic_binary_type key ->
 Σ ⨾ Γ ⊢ a : literal_nat_type key ->
 Σ ⨾ Γ ⊢ b : literal_nat_type key ->
 Σ ⨾ Γ ⊢ arithmetic_call key f a b : literal_nat_type key.
Proof.
 intros function first second. pose proof (typing_wf_local function) as local.
 change (typing Σ Γ (arithmetic_call key f a b) ((literal_nat_type key){0 := b})).
 apply type_App.
 - now apply arithmetic_domain.
 - apply (literal_rule_type_typing _ key md view); [now apply arithmetic_context|exact found].
 - change (typing Σ Γ (arithmetic_apply key (arithmetic_unary_type key) f a)
      ((arithmetic_unary_type key){0 := a})).
   apply type_App.
   + now apply arithmetic_domain.
   + apply arithmetic_unary_type_sorted. now apply arithmetic_context.
   + exact function.
   + exact first.
 - exact second.
Qed.

Lemma arithmetic_apply_congruence Γ result f g a b :
 Σ ⨾ Γ ,, vass arithmetic_binder Sort.type1 (literal_nat_type key) ⊢ result : tSort Sort.type1 ->
 Σ ⨾ Γ ⊢ f ≡ g : tProd arithmetic_binder Sort.type1 Sort.type1 (literal_nat_type key) result ->
 Σ ⨾ Γ ⊢ a ≡ b : literal_nat_type key ->
 Σ ⨾ Γ ⊢ arithmetic_apply key result f a ≡ arithmetic_apply key result g b : (result{0 := a}).
Proof.
 intros sorted functions arguments.
 pose proof (typing_wf_local (conv_typing wfΣ _ _ _ _ functions).1) as local.
 apply conv_App.
 - reflexivity.
 - apply eq_sort_refl.
 - apply wf_sort_type1.
 - apply eq_sort_refl.
 - apply wf_sort_type1.
 - now apply arithmetic_domain.
 - apply conv_Refl. exact (literal_rule_type_typing Γ key md view local found).
 - now apply conv_Refl.
 - exact functions.
 - exact arguments.
Qed.

Lemma arithmetic_call_congruence Γ f a a' b b' :
 Σ ⨾ Γ ⊢ f : arithmetic_binary_type key ->
 Σ ⨾ Γ ⊢ a ≡ a' : literal_nat_type key ->
 Σ ⨾ Γ ⊢ b ≡ b' : literal_nat_type key ->
 Σ ⨾ Γ ⊢ arithmetic_call key f a b ≡ arithmetic_call key f a' b' : literal_nat_type key.
Proof.
 intros function first second. pose proof (typing_wf_local function) as local.
 change (convSpec0 typing Σ Γ (arithmetic_call key f a b)
   (arithmetic_call key f a' b') ((literal_nat_type key){0 := b})).
 apply arithmetic_apply_congruence.
 - apply (literal_rule_type_typing _ key md view); [now apply arithmetic_context|exact found].
 - change (convSpec0 typing Σ Γ (arithmetic_apply key (arithmetic_unary_type key) f a)
     (arithmetic_apply key (arithmetic_unary_type key) f a') ((arithmetic_unary_type key){0 := a})).
   apply arithmetic_apply_congruence.
   + apply arithmetic_unary_type_sorted. now apply arithmetic_context.
   + now apply conv_Refl.
   + exact first.
 - exact second.
Qed.

Lemma arithmetic_self_conversion Γ A (self : literal_self_view key A) :
 forall T a b, Σ ⨾ Γ ⊢ A : T ->
 Σ ⨾ Γ ⊢ a ≡ b : literal_nat_type key -> Σ ⨾ Γ ⊢ a ≡ b : A.
Proof.
 induction self as [|s s' A self ih]; intros T a b sorted converted; [exact converted|].
 destruct (inversion_tUp sorted) as [inner [target ordered]].
 eapply conv_Raise; [exact (ih _ a b inner converted)|exact inner|exact target|exact ordered].
Qed.

Lemma arithmetic_successor_congruence Γ a b :
 Σ ⨾ Γ ⊢ a ≡ b : literal_nat_type key ->
 Σ ⨾ Γ ⊢ literal_nat_next key a ≡ literal_nat_next key b : literal_nat_type key.
Proof.
 intros converted. pose proof (typing_wf_local (conv_typing wfΣ _ _ _ _ converted).1) as local.
 pose proof (literal_rule_declared_next _ _ view found) as declared.
 pose proof (literal_rule_header _ _ view) as header.
 destruct header as [_ [_ [params [free rest]]]].
 pose proof (literal_empty_instance (Σ := Σ) _ free) as instance.
 pose proof (literal_rule_next_view _ _ view) as field.
 destruct field as [d args no_body indices self].
 destruct d as [na bo A sd]; cbn in no_body,self,args; subst bo.
 pose proof (conv_boundary_cstr_telescope (wfΣ := wfΣ) local declared instance) as fields.
 unfold cstr_telescope in fields. rw params args in fields.
 change (wf_local Σ (Γ ,, vass na sd@[[]] A@[[]])) in fields.
 destruct (All_local_env_tip fields).2 as [_ [s [sorted _]]].
 replace (literal_nat_type key) with
   (cstr_node_type (mkInd key 0) md (literal_rule_next _ _ view) [] [a])
   by (unfold cstr_node_type, cstr_node_indices; rw params indices; reflexivity).
 eapply conv_Construct; [exact local|exact declared|exact instance|exact instance| |].
 - constructor.
 - unfold cstr_telescope. rw params args.
   change (conv_ctx_inst (convSpec0 typing Σ) Γ [a] [b] [vass na sd@[[]] A@[[]]]).
   apply conv_ctx_inst_ass; [|constructor].
   exact (arithmetic_self_conversion Γ _ (literal_self_instance key A self []) _ a b sorted converted).
Qed.

Lemma arithmetic_literal_call_typing Γ f a b :
 Σ ⨾ Γ ⊢ f : arithmetic_binary_type key ->
 Σ ⨾ Γ ⊢ arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) b) :
   literal_nat_type key.
Proof.
 intro function. apply arithmetic_call_typing; [exact function| |].
 all: eapply type_Nat with (view := view); [exact (typing_wf_local function)|exact found].
Qed.
(** These equations must be obtained by conversion checking the actual
    implementation. This record alone does not authorize acceleration. *)
Record arithmetic_addition_equations Γ f := {
 arithmetic_addition_zero : forall a,
  convSpec0 typing Σ Γ
   (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.of_N 0)))
   (tNat (mkInd key 0) a) (literal_nat_type key);
 arithmetic_addition_successor : forall a b,
  convSpec0 typing Σ Γ
   (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.succ b)))
   (literal_nat_next key (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) b)))
   (literal_nat_type key)
}.

Lemma arithmetic_addition_conversion Γ f :
 wf_local Σ Γ -> arithmetic_addition_equations Γ f ->
 forall a b,
 Σ ⨾ Γ ⊢
  arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) b) ≡
  tNat (mkInd key 0) (NatLit.add a b) : literal_nat_type key.
Proof.
 intros local [zero step] a [b]. induction b using N.peano_rect.
 - rewrite ((proj1 NatArithmetic.binary_addition_equations) a). exact (zero a).
 - change (convSpec0 typing Σ Γ
    (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.succ (NatLit.of_N b))))
    (tNat (mkInd key 0) (NatLit.add a (NatLit.succ (NatLit.of_N b)))) (literal_nat_type key)).
   change (convSpec0 typing Σ Γ
    (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.of_N b)))
    (tNat (mkInd key 0) (NatLit.add a (NatLit.of_N b))) (literal_nat_type key)) in IHb.
   eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact (step a (NatLit.of_N b))|].
   eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact (arithmetic_successor_congruence _ _ _ IHb)|].
   rewrite ((proj2 NatArithmetic.binary_addition_equations) a (NatLit.of_N b)).
   apply conv_Sym.
   pose proof (literal_rule_conversion wfΣ Γ key md view
      (NatLit.succ (NatLit.add a (NatLit.of_N b))) local found) as unfolded.
   unfold nat_literal_view in unfolded. rewrite NatLit.pred_view_succ in unfolded. exact unfolded.
Qed.

Lemma arithmetic_closed_function Γ f :
 Σ ⨾ [] ⊢ f : arithmetic_binary_type key -> wf_local Σ Γ ->
 Σ ⨾ Γ ⊢ f : arithmetic_binary_type key.
Proof.
 intros function local.
 pose proof (subject_closed (wfΣ := wfΣ) function) as closed.
 have extended : wf_local Σ ([] ,,, Γ).
 { change (wf_local Σ (Γ ++ [])). now rewrite app_nil_r. }
 pose proof (weakening (gcc := gcc) Σ [] Γ f (arithmetic_binary_type key)
   wfΣ extended function) as weakened.
 rewrite app_context_nil_l in weakened.
 rewrite (lift_closed _ 0 f closed) in weakened.
 cbn [arithmetic_binary_type arithmetic_unary_type literal_nat_type lift0 lift] in weakened.
 exact weakened.
Qed.
Lemma arithmetic_two_context_wf : wf_local Σ (arithmetic_two_context key).
Proof.
 change (wf_local Σ ([] ,, vass arithmetic_binder Sort.type1 (literal_nat_type key)
  ,, vass arithmetic_binder Sort.type1 (literal_nat_type key))).
 apply arithmetic_context. apply arithmetic_context. constructor.
Qed.
Lemma arithmetic_two_first :
 Σ ⨾ arithmetic_two_context key ⊢ tRel 1 : literal_nat_type key.
Proof.
 change (typing Σ (arithmetic_two_context key) (tRel 1)
  (lift0 2 (literal_nat_type key))).
 apply (type_Rel Σ (arithmetic_two_context key) 1
  (vass arithmetic_binder Sort.type1 (literal_nat_type key)));
  [apply wf_local_c_of_wf_local, arithmetic_two_context_wf|reflexivity].
Qed.
Lemma arithmetic_two_second :
 Σ ⨾ arithmetic_two_context key ⊢ tRel 0 : literal_nat_type key.
Proof.
 change (typing Σ (arithmetic_two_context key) (tRel 0)
  (lift0 1 (literal_nat_type key))).
 apply (type_Rel Σ (arithmetic_two_context key) 0
  (vass arithmetic_binder Sort.type1 (literal_nat_type key)));
  [apply wf_local_c_of_wf_local, arithmetic_two_context_wf|reflexivity].
Qed.

Record arithmetic_open_addition_equations f := {
 arithmetic_open_addition_zero :
  convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_call key f (tRel 1) (tNat (mkInd key 0) (NatLit.of_N 0)))
   (tRel 1) (literal_nat_type key);
 arithmetic_open_addition_successor :
  convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_call key f (tRel 1) (literal_nat_next key (tRel 0)))
   (literal_nat_next key (arithmetic_call key f (tRel 1) (tRel 0)))
   (literal_nat_type key)
}.

Lemma arithmetic_two_substitution Γ a b :
 Σ ⨾ Γ ⊢ a : literal_nat_type key -> Σ ⨾ Γ ⊢ b : literal_nat_type key ->
 well_subst Σ (arithmetic_two_context key) (arithmetic_two_subst a b) Γ.
Proof.
 intros first second. split.
 - intros [|[|n]] d found_d.
   + cbn [arithmetic_two_context] in found_d. injection found_d as <-.
     cbn [arithmetic_two_subst lift0 lift literal_nat_type inst]. exact second.
   + cbn [arithmetic_two_context] in found_d. injection found_d as <-.
     cbn [arithmetic_two_subst lift0 lift literal_nat_type inst]. exact first.
   + change (nth_error [] n = Some d) in found_d.
     rewrite nth_error_nil in found_d. discriminate found_d.
 - intros [|[|n]] d found_d body present.
   + cbn [arithmetic_two_context] in found_d. injection found_d as <-. discriminate present.
   + cbn [arithmetic_two_context] in found_d. injection found_d as <-. discriminate present.
   + change (nth_error [] n = Some d) in found_d.
     rewrite nth_error_nil in found_d. discriminate found_d.

Qed.

Lemma arithmetic_open_addition_instances f :
 Σ ⨾ [] ⊢ f : arithmetic_binary_type key -> arithmetic_open_addition_equations f ->
 forall Γ, wf_local Σ Γ -> arithmetic_addition_equations Γ f.
Proof.
 intros function [zero step] Γ local.
 pose proof (subject_closed (wfΣ := wfΣ) function) as closed.
 have function_here := arithmetic_closed_function Γ f function local.
 constructor.
 - intro a.
   pose (a' := tNat (mkInd key 0) a).
   pose (b' := tNat (mkInd key 0) (NatLit.of_N 0)).
   assert (first : typing Σ Γ a' (literal_nat_type key))
     by (apply type_Nat with (view := view);
     first [assumption|now apply wf_local_c_of_wf_local]).
   assert (second : typing Σ Γ b' (literal_nat_type key))
     by (apply type_Nat with (view := view);
     first [assumption|now apply wf_local_c_of_wf_local]).
   pose proof (convSpec0_inst (wfΣ := wfΣ) local
     (arithmetic_two_substitution Γ a' b' first second) eq_refl zero) as converted.
   cbn [arithmetic_call arithmetic_apply arithmetic_unary_type literal_nat_type inst
     arithmetic_two_subst map] in converted.
   rewrite !(inst_closed0 (arithmetic_two_subst a' b') f closed) in converted.
   exact converted.
 - intros a b.
   pose (a' := tNat (mkInd key 0) a).
   pose (b' := tNat (mkInd key 0) b).
   assert (first : typing Σ Γ a' (literal_nat_type key))
     by (apply type_Nat with (view := view);
     first [assumption|now apply wf_local_c_of_wf_local]).
   assert (second : typing Σ Γ b' (literal_nat_type key))
     by (apply type_Nat with (view := view);
     first [assumption|now apply wf_local_c_of_wf_local]).
   pose proof (convSpec0_inst (wfΣ := wfΣ) local
     (arithmetic_two_substitution Γ a' b' first second) eq_refl step) as converted.
   cbn [arithmetic_call arithmetic_apply arithmetic_unary_type literal_nat_type
     literal_nat_next inst arithmetic_two_subst map] in converted.
   rewrite !(inst_closed0 (arithmetic_two_subst a' b') f closed) in converted.
   eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)| |exact converted].
   apply arithmetic_call_congruence.
   + exact function_here.
   + apply conv_Refl. exact first.
   + pose proof (literal_rule_conversion wfΣ Γ key md view (NatLit.succ b) local found) as unfolded.
     unfold nat_literal_view in unfolded. rewrite NatLit.pred_view_succ in unfolded. exact unfolded.
Qed.

End Typing.
