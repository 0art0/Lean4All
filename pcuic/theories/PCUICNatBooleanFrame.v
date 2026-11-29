(* Distributed under the terms of the MIT license. *)
(** A Boolean decision frame abstracts the proof-producing wrapper separately
    from the arithmetic predicate. All proposition arguments remain opaque. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic
 PCUICNatBoolean PCUICNatChoice PCUICNatChoiceSubstitution PCUICNatContinuations
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICWeakeningTyp PCUICLiftSubst PCUICTelescopeType PCUICSubstCongr PCUICNatDependentArguments.

Definition arithmetic_code_function_type domain :=
 tProd arithmetic_binder Sort.type1 Sort.type1 domain (tSort sSProp).
Definition arithmetic_code_apply domain f x :=
 tApp arithmetic_binder Sort.type1 Sort.type1 domain (tSort sSProp) f x.
Definition boolean_frame_p := [vass arithmetic_binder Sort.type1 (tSort sSProp)].
Definition boolean_frame_b boolean :=
 vass arithmetic_binder Sort.type1 (literal_nat_type boolean) :: boolean_frame_p.
Definition boolean_frame_yes_map boolean positive :=
 vass arithmetic_proof_binder sSProp
  (arithmetic_proof_map_type (arithmetic_code_apply (literal_nat_type boolean) positive (tRel 0)) (tRel 1))
  :: boolean_frame_b boolean.
Definition boolean_frame_no_map boolean negate positive negative :=
 vass arithmetic_proof_binder sSProp
  (arithmetic_proof_map_type (arithmetic_code_apply (literal_nat_type boolean) negative (tRel 1))
   (arithmetic_code_apply (tSort sSProp) negate (tRel 2)))
  :: boolean_frame_yes_map boolean positive.
Definition boolean_frame_yes key boolean negate positive negative :=
 vass arithmetic_binder Sort.type1 (arithmetic_continuation_type key (tRel 3))
  :: boolean_frame_no_map boolean negate positive negative.
Definition arithmetic_boolean_frame_context key boolean negate positive negative :=
 vass arithmetic_binder Sort.type1
  (arithmetic_continuation_type key (arithmetic_code_apply (tSort sSProp) negate (tRel 4)))
  :: boolean_frame_yes key boolean negate positive negative.
Definition arithmetic_boolean_frame_type key boolean negate positive negative :=
 it_mkProd_or_LetIn (arithmetic_boolean_frame_context key boolean negate positive negative)
  Sort.type1 (literal_nat_type key).

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (sprop_valid : wf_sort Σ sSProp).
Lemma arithmetic_closed_code_function Γ domain f :
 wf_local Σ Γ -> Σ ⨾ [] ⊢ f : arithmetic_code_function_type domain ->
 Σ ⨾ Γ ⊢ f : arithmetic_code_function_type domain.
Proof.
 intros local typed.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local typed) as lifted.
 cbn [app_context] in lifted. exact lifted.
Qed.
Lemma arithmetic_code_application Γ domain f x :
 Σ ⨾ Γ ⊢ domain : tSort Sort.type1 ->
 Σ ⨾ Γ ⊢ f : arithmetic_code_function_type domain -> Σ ⨾ Γ ⊢ x : domain ->
 Σ ⨾ Γ ⊢ arithmetic_code_apply domain f x : tSort sSProp.
Proof.
 intros sorted function argument.
 change (typing Σ Γ (arithmetic_code_apply domain f x) ((tSort sSProp){0:=x})).
 apply type_App; [now apply arithmetic_handler_domain| |exact function|exact argument].
 apply type_Sort; [apply wf_local_c_of_wf_local; constructor;[exact (typing_wf_local sorted)|now apply arithmetic_handler_domain]|exact sprop_valid].
Qed.
Lemma arithmetic_code_function_sorted Γ domain :
 Σ ⨾ Γ ⊢ domain : tSort Sort.type1 ->
 Σ ⨾ Γ ⊢ arithmetic_code_function_type domain : tSort Sort.type1.
Proof.
 intros sorted. unfold arithmetic_code_function_type.
 replace (tSort Sort.type1) with
  (tSort (Sort.sort_of_product Sort.type1 Sort.type1)) by now rewrite sort_of_product_idem.
 apply type_Prod; [now apply arithmetic_handler_domain|].
 apply type_Sort;[apply wf_local_c_of_wf_local; constructor;[exact (typing_wf_local sorted)|now apply arithmetic_handler_domain]|exact sprop_valid].
Qed.
Lemma arithmetic_proof_map_sorted Γ P Q :
 Σ ⨾ Γ ⊢ P : tSort sSProp -> Σ ⨾ Γ ⊢ Q : tSort sSProp ->
 Σ ⨾ Γ ⊢ arithmetic_proof_map_type P Q : tSort sSProp.
Proof.
 intros source target. unfold arithmetic_proof_map_type.
 change (typing Σ Γ (tProd arithmetic_proof_binder sSProp sSProp P (lift0 1 Q))
  (tSort (Sort.sort_of_product sSProp sSProp))).
 apply type_Prod; [now apply arithmetic_proof_domain|].
 exact (weakening (gcc := gcc) Σ Γ [vass arithmetic_proof_binder sSProp P]
  Q (tSort sSProp) wfΣ (arithmetic_proof_context Γ P source) target).
Qed.

Context {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd))
 (negate positive negative : term)
 (negate_typed : typing Σ [] negate (arithmetic_code_function_type (tSort sSProp)))
 (positive_typed : typing Σ [] positive (arithmetic_code_function_type (literal_nat_type boolean)))
 (negative_typed : typing Σ [] negative (arithmetic_code_function_type (literal_nat_type boolean))).

Lemma arithmetic_boolean_frame_context_wf :
 wf_local Σ (arithmetic_boolean_frame_context key boolean negate positive negative).
Proof.
 assert (p_local : wf_local Σ boolean_frame_p).
 { constructor;[constructor|apply arithmetic_handler_domain;apply type_Sort;[constructor|exact sprop_valid]]. }
 assert (b_local : wf_local Σ (boolean_frame_b boolean)).
 { constructor;[exact p_local|apply arithmetic_handler_domain;exact (arithmetic_boolean_type_typing bview bfound _ p_local)]. }
 assert (p_b : typing Σ (boolean_frame_b boolean) (tRel 1) (tSort sSProp))
  by exact (type_Rel Σ _ 1 (vass arithmetic_binder Sort.type1 (tSort sSProp)) b_local eq_refl).
 assert (b_b : typing Σ (boolean_frame_b boolean) (tRel 0) (literal_nat_type boolean))
  by exact (type_Rel Σ _ 0 (vass arithmetic_binder Sort.type1 (literal_nat_type boolean)) b_local eq_refl).
 assert (ym_local : wf_local Σ (boolean_frame_yes_map boolean positive)).
 { constructor;[exact b_local|apply arithmetic_proof_domain;apply arithmetic_proof_map_sorted;[|exact p_b]].
   eapply arithmetic_code_application;[exact (arithmetic_boolean_type_typing bview bfound _ b_local)|
    exact (arithmetic_closed_code_function _ _ _ b_local positive_typed)|exact b_b]. }
 assert (p_ym : typing Σ (boolean_frame_yes_map boolean positive) (tRel 2) (tSort sSProp))
  by exact (type_Rel Σ _ 2 (vass arithmetic_binder Sort.type1 (tSort sSProp)) ym_local eq_refl).
 assert (b_ym : typing Σ (boolean_frame_yes_map boolean positive) (tRel 1) (literal_nat_type boolean))
  by exact (type_Rel Σ _ 1 (vass arithmetic_binder Sort.type1 (literal_nat_type boolean)) ym_local eq_refl).
 assert (nm_local : wf_local Σ (boolean_frame_no_map boolean negate positive negative)).
 { constructor;[exact ym_local|apply arithmetic_proof_domain;apply arithmetic_proof_map_sorted].
   - eapply arithmetic_code_application;[exact (arithmetic_boolean_type_typing bview bfound _ ym_local)|
      exact (arithmetic_closed_code_function _ _ _ ym_local negative_typed)|exact b_ym].
   - eapply arithmetic_code_application;[apply type_Sort;first [assumption|now apply wf_local_c_of_wf_local]|
      exact (arithmetic_closed_code_function _ _ _ ym_local negate_typed)|exact p_ym]. }
 assert (p_nm : typing Σ (boolean_frame_no_map boolean negate positive negative) (tRel 3) (tSort sSProp))
  by exact (type_Rel Σ _ 3 (vass arithmetic_binder Sort.type1 (tSort sSProp)) nm_local eq_refl).
 assert (yes_local : wf_local Σ (boolean_frame_yes key boolean negate positive negative)).
 { constructor;[exact nm_local|apply arithmetic_handler_domain;exact (arithmetic_continuation_sorted view found _ _ p_nm)]. }
 assert (p_yes : typing Σ (boolean_frame_yes key boolean negate positive negative) (tRel 4) (tSort sSProp))
  by exact (type_Rel Σ _ 4 (vass arithmetic_binder Sort.type1 (tSort sSProp)) yes_local eq_refl).
 constructor;[exact yes_local|apply arithmetic_handler_domain;apply (arithmetic_continuation_sorted view found)].
 eapply arithmetic_code_application;[apply type_Sort;first [assumption|now apply wf_local_c_of_wf_local]|
   exact (arithmetic_closed_code_function _ _ _ yes_local negate_typed)|exact p_yes].
Qed.

Lemma arithmetic_boolean_frame_sorted :
 Σ ⨾ [] ⊢ arithmetic_boolean_frame_type key boolean negate positive negative : tSort Sort.type1.
Proof.
 pose proof arithmetic_boolean_frame_context_wf as local.
 pose proof (literal_rule_type_typing _ key md view local found) as result.
 pose proof (type_it_mkProd_or_LetIn wfΣ (arithmetic_boolean_frame_context key boolean negate positive negative) [] (literal_nat_type key) Sort.type1 local result) as sorted.
 assert (sorts : it_sort_of_prod (arithmetic_boolean_frame_context key boolean negate positive negative) Sort.type1 = Sort.type1).
 { unfold arithmetic_boolean_frame_context, boolean_frame_yes, boolean_frame_no_map,
    boolean_frame_yes_map, boolean_frame_b, boolean_frame_p.
   rewrite !it_sort_of_prod_cons. cbn [sort_of_prod_or_LetIn vass decl_body decl_sort].
   rewrite !sort_of_product_idem. reflexivity. }
 rewrite sorts in sorted. exact sorted.
Qed.
End Typing.

From MetaRocq.PCUIC Require Import PCUICSubstitution PCUICSubslet.
Definition arithmetic_boolean_frame_tail key boolean negate positive negative :=
 firstn 4 (arithmetic_boolean_frame_context key boolean negate positive negative).
Definition arithmetic_boolean_boundary_context key boolean negate positive negative bit :=
 subst_context [arithmetic_boolean boolean bit] 0
  (arithmetic_boolean_frame_tail key boolean negate positive negative) ++ boolean_frame_p.
Definition arithmetic_boolean_boundary_body boolean bit body :=
 subst [arithmetic_boolean boolean bit] 4 body.

Section Boundaries.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (sprop_valid : wf_sort Σ sSProp)
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Lemma arithmetic_boolean_boundary_typing key negate positive negative body bit :
 Σ ⨾ arithmetic_boolean_frame_context key boolean negate positive negative ⊢
  body : literal_nat_type key ->
 Σ ⨾ arithmetic_boolean_boundary_context key boolean negate positive negative bit ⊢
  arithmetic_boolean_boundary_body boolean bit body : literal_nat_type key.
Proof.
 intros typed.
 assert (p_local : wf_local Σ boolean_frame_p).
 { constructor;[constructor|apply arithmetic_handler_domain;apply type_Sort;[constructor|exact sprop_valid]]. }
 assert (arg : subslet Σ boolean_frame_p [arithmetic_boolean boolean bit]
  [vass arithmetic_binder Sort.type1 (literal_nat_type boolean)]).
 { constructor;[constructor|].
   exact (arithmetic_boolean_typing bview bfound boolean_frame_p bit p_local). }
 pose proof (substitution (wfΣ := wfΣ) (Γ := boolean_frame_p)
  (Γ' := [vass arithmetic_binder Sort.type1 (literal_nat_type boolean)])
  (Δ := arithmetic_boolean_frame_tail key boolean negate positive negative) arg typed) as result.
 exact result.
Qed.
End Boundaries.

Definition arithmetic_frame_handler (key boolean : kername) (negate : term) (bit : bool) :=
 tRel (if bit then 1 else 0).
Definition arithmetic_frame_handler_domain (boolean : kername) (negate : term) (bit : bool) :=
 if bit then tRel 4 else
 lift0 1 (subst [arithmetic_boolean boolean bit] 3
  (arithmetic_code_apply (tSort sSProp) negate (tRel 4))).

Section Handler.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.
Lemma arithmetic_boolean_frame_handler key boolean negate positive negative bit :
 wf_local Σ (arithmetic_boolean_boundary_context key boolean negate positive negative bit) ->
 Σ ⨾ arithmetic_boolean_boundary_context key boolean negate positive negative bit ⊢
  arithmetic_frame_handler key boolean negate bit :
  arithmetic_continuation_type key (arithmetic_frame_handler_domain boolean negate bit).
Proof.
 intros local. destruct bit.
 - exact (type_Rel Σ _ 1 (vass arithmetic_binder Sort.type1
    (arithmetic_continuation_type key (tRel 2))) local eq_refl).
 - exact (type_Rel Σ _ 0 (vass arithmetic_binder Sort.type1
    (arithmetic_continuation_type key (subst [arithmetic_boolean boolean false] 3
      (arithmetic_code_apply (tSort sSProp) negate (tRel 4))))) local eq_refl).
Qed.
End Handler.

From MetaRocq.PCUIC Require Import PCUICClosed PCUICClosedTyp.
Lemma arithmetic_frame_handler_domain_closed boolean negate bit :
 closedn 0 negate ->
 arithmetic_frame_handler_domain boolean negate bit =
 if bit then tRel 4 else arithmetic_code_apply (tSort sSProp) negate (tRel 4).
Proof.
 intros closed. destruct bit;[reflexivity|].
 cbn [arithmetic_frame_handler_domain arithmetic_code_apply subst1 subst lift literal_nat_type arithmetic_boolean].
 rewrite (subst_closedn [arithmetic_boolean boolean false] 3 negate
  (closed_upwards 3 closed ltac:(lia))).
 rewrite (lift_closed 1 0 negate closed). reflexivity.
Qed.

Section HandlerDomain.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (sprop_valid : wf_sort Σ sSProp).
Lemma arithmetic_frame_handler_domain_sort key boolean negate positive negative bit :
 Σ ⨾ [] ⊢ negate : arithmetic_code_function_type (tSort sSProp) ->
 wf_local Σ (arithmetic_boolean_boundary_context key boolean negate positive negative bit) ->
 Σ ⨾ arithmetic_boolean_boundary_context key boolean negate positive negative bit ⊢
  arithmetic_frame_handler_domain boolean negate bit : tSort sSProp.
Proof.
 intros typed local.
 rewrite arithmetic_frame_handler_domain_closed by exact (subject_closed typed).
 assert (p : typing Σ (arithmetic_boolean_boundary_context key boolean negate positive negative bit)
  (tRel 4) (tSort sSProp))
  by exact (type_Rel Σ _ 4 (vass arithmetic_binder Sort.type1 (tSort sSProp)) local eq_refl).
 destruct bit;[exact p|]. eapply (arithmetic_code_application sprop_valid);[apply type_Sort;first [assumption|now apply wf_local_c_of_wf_local]| |exact p].
 exact (arithmetic_closed_code_function wfΣ _ _ _ local typed).
Qed.
End HandlerDomain.

(** Deleting the Boolean argument and then substituting the remaining five
    arguments agrees with substituting all six arguments at once. *)
Lemma arithmetic_frame_boundary_substitution boolean bit body no yes map_no map_yes P :
 subst0 [no;yes;map_no;map_yes;arithmetic_boolean boolean bit;P] body =
 subst0 [no;yes;map_no;map_yes;P] (arithmetic_boolean_boundary_body boolean bit body).
Proof.
 change (subst ([no;yes;map_no;map_yes] ++ [arithmetic_boolean boolean bit;P]) 0 body =
  subst ([no;yes;map_no;map_yes] ++ [P]) 0
   (subst [arithmetic_boolean boolean bit] 4 body)).
 rewrite !subst_app_simpl. cbn [length Nat.add]. f_equal.
 change (subst ([arithmetic_boolean boolean bit] ++ [P]) 4 body =
  subst [P] 4 (subst [arithmetic_boolean boolean bit] 4 body)).
 rewrite subst_app_decomp. destruct bit;reflexivity.
Qed.

Section Instances.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).

(** The finite checked equation is transported to a computation converted to
    the chosen Boolean. Related dependent arguments are typed evidence, not
    an additional arithmetic law; registration must construct that evidence. *)
Lemma arithmetic_frame_equation_instance Γ key boolean negate positive negative body bit
 ss no yes map_no map_yes P rhs :
 wf_local Σ Γ ->
 Σ ⨾ arithmetic_boolean_frame_context key boolean negate positive negative ⊢ body : literal_nat_type key ->
 conv_subslet (Σ := Σ) Γ ss [no;yes;map_no;map_yes;arithmetic_boolean boolean bit;P]
  (arithmetic_boolean_frame_context key boolean negate positive negative) ->
 subslet Σ Γ [no;yes;map_no;map_yes;P]
  (arithmetic_boolean_boundary_context key boolean negate positive negative bit) ->
 Σ ⨾ arithmetic_boolean_boundary_context key boolean negate positive negative bit ⊢
  arithmetic_boolean_boundary_body boolean bit body ≡ rhs : literal_nat_type key ->
 Σ ⨾ Γ ⊢ subst0 ss body ≡ subst0 [no;yes;map_no;map_yes;P] rhs : literal_nat_type key.
Proof.
 intros local typed related arguments equation.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local typed) as here.
 pose proof (typing_subst_congr_list (wfΣ := wfΣ) local related here) as compared.
 change (convSpec0 typing Σ Γ (subst0 ss body)
  (subst0 [no;yes;map_no;map_yes;arithmetic_boolean boolean bit;P] body) (literal_nat_type key)) in compared.
 rewrite arithmetic_frame_boundary_substitution in compared.
 pose proof (arithmetic_dependent_equation wfΣ Γ
  (arithmetic_boolean_boundary_context key boolean negate positive negative bit)
  [no;yes;map_no;map_yes;P] [no;yes;map_no;map_yes;P]
  _ _ _ local (conv_subslet_refl arguments) equation eq_refl) as instantiated.
 change (convSpec0 typing Σ Γ
  (subst0 [no;yes;map_no;map_yes;P] (arithmetic_boolean_boundary_body boolean bit body))
  (subst0 [no;yes;map_no;map_yes;P] rhs) (literal_nat_type key)) in instantiated.
 eapply conv_Trans;[exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact compared|exact instantiated].
Qed.
End Instances.
