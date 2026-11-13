(* Distributed under the terms of the MIT license. *)
(** Compose independently checked worker equations without identifying erased
    application annotations. All witnesses remain actual typed PCUIC terms;
    squashing is preserved throughout. This is not an extra conversion rule. *)
From Stdlib Require Import NArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatArithmeticFuel.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICConversionChain
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatArithmetic PCUICNatContinuations PCUICNatFuelArithmetic PCUICInstDef PCUICSigmaCalculus
 PCUICNatBooleanFrame PCUICNatChoice PCUICSubstitution PCUICSubslet PCUICNatBoolean PCUICSubstCongr PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionVerdicts TemplateNatWorkerEquation
 TemplateConversionFoundations TemplateNatBooleanFrameValidation.
Local Open Scope type_scope.

Record arithmetic_worker_conversion_witness
 {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
 (key : kername) (lhs rhs : Ast.term) := {
 worker_conversion_left : term;
 worker_conversion_right : term;
 worker_conversion_equation : convSpec0 typing Σ Γ
   worker_conversion_left worker_conversion_right (literal_nat_type key);
 worker_conversion_left_erasure : trans worker_conversion_left = lhs;
 worker_conversion_right_erasure : trans worker_conversion_right = rhs
}.
Definition arithmetic_worker_conversion
 {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
 (key : kername) (lhs rhs : Ast.term) : Prop :=
 ∥ arithmetic_worker_conversion_witness Σ Γ key lhs rhs ∥.

Section Conversion.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {Γ : context} {key : kername}.
Local Notation "l ≈ r" := (arithmetic_worker_conversion Σ Γ key l r) (at level 70).

Lemma arithmetic_worker_conversion_refl t raw :
 typing Σ Γ t (literal_nat_type key) -> trans t = raw -> raw ≈ raw.
Proof.
 intros typed erased;apply sq.
 refine {| worker_conversion_left := t; worker_conversion_right := t |};
  [now apply conv_Refl|exact erased|exact erased].
Qed.

Lemma arithmetic_worker_conversion_sym l r : l ≈ r -> r ≈ l.
Proof.
 intros [[left right equation erased_left erased_right]];apply sq.
 refine {| worker_conversion_left := right;worker_conversion_right := left |};
  [now apply conv_Sym|exact erased_right|exact erased_left].
Qed.

(** Two inferred copies of the same erased middle term need not have
    identical caches. Existing erasure coherence supplies their conversion. *)
Lemma arithmetic_worker_conversion_trans l m r : l ≈ m -> m ≈ r -> l ≈ r.
Proof.
 intros [[left middle equation left_erased middle_erased]]
  [[middle' right equation' middle_erased' right_erased]].
 pose proof (conv_typing wfΣ _ _ _ _ equation) as [left_typed middle_typed].
 pose proof (conv_typing wfΣ _ _ _ _ equation') as [middle_typed' right_typed].
 assert (same : trans middle = trans middle') by congruence.
 destruct (template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
  same middle_typed middle_typed' (chain_nil _ _ _)) as [bridge].
 apply sq. refine {| worker_conversion_left := left;worker_conversion_right := right;
  worker_conversion_left_erasure := left_erased;worker_conversion_right_erasure := right_erased |}.
 eapply conv_Trans;[exact (typing_closed_context left_typed)|exact equation|].
 eapply conv_Trans;[exact (typing_closed_context left_typed)|exact bridge|exact equation'].
Qed.

Lemma arithmetic_worker_conversion_realize l r left right :
 l ≈ r -> typing Σ Γ left (literal_nat_type key) ->
 typing Σ Γ right (literal_nat_type key) -> trans left = l -> trans right = r ->
 ∥ convSpec0 typing Σ Γ left right (literal_nat_type key) ∥.
Proof.
 intros [[l' r' equation el er]] left_typed right_typed erased_left erased_right.
 pose proof (conv_typing wfΣ _ _ _ _ equation) as [tl tr].
 assert (same_left : trans left = trans l') by congruence.
 assert (same_right : trans r' = trans right) by congruence.
 destruct (template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
  same_left left_typed tl (chain_nil _ _ _)) as [left_bridge].
 destruct (template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
  same_right tr right_typed (chain_nil _ _ _)) as [right_bridge].
 apply sq. eapply conv_Trans;[exact (typing_closed_context left_typed)|exact left_bridge|].
 eapply conv_Trans;[exact (typing_closed_context left_typed)|exact equation|exact right_bridge].
Qed.

(** Retype an unchanged opaque proof when independently checked proposition
    codes have the same erasure. This compares codes, never proof bodies. *)
Lemma arithmetic_worker_opaque_erasure proof P Q :
 typing Σ Γ proof P -> typing Σ Γ P (tSort sSProp) ->
 typing Σ Γ Q (tSort sSProp) -> trans P = trans Q ->
 ∥ typing Σ Γ proof Q ∥.
Proof.
 intros typed sorted sorted' erased.
 destruct (template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
  erased sorted sorted' (chain_nil _ _ _)) as [codes].
 apply sq. eapply type_Conv;[exact typed|exact sorted'|exact codes].
Qed.

Lemma arithmetic_worker_certificate_at_context raw_context l r
 (certificate : arithmetic_worker_equation_certificate (Σ := Σ) (key := key) raw_context l r) :
 checked_worker_context _ _ _ certificate = Γ -> l ≈ r.
Proof.
 destruct certificate as [source_context left right local erased_context tl tr le re equation].
 cbn;intros same;subst source_context.
 apply sq. exact {| worker_conversion_left := left;worker_conversion_right := right;
  worker_conversion_equation := equation;worker_conversion_left_erasure := le;
  worker_conversion_right_erasure := re |}.
Qed.

Lemma arithmetic_worker_conversion_substitution Δ arguments l r :
 wf_local Σ Δ -> subslet Σ Δ arguments Γ -> l ≈ r ->
 arithmetic_worker_conversion Σ Δ key
  (Ast.subst (map trans arguments) 0 l) (Ast.subst (map trans arguments) 0 r).
Proof.
 intros target substituted [[left right equation erased_left erased_right]].
 pose proof (conv_typing wfΣ _ _ _ _ equation) as [tl tr].
 pose proof (typing_wf_local tl) as source.
 pose proof (wf_local_weaken (wfΣ := wfΣ) target source) as extended.
 pose proof (convSpec0_weaken_ctx (wfΣ := wfΣ) (M := left) (N := right) (A := literal_nat_type key) target source
  (subject_closed tl) (subject_closed tr) ltac:(reflexivity) equation) as weakened.
 pose proof (substitution_convSpec0 (wfΣ := wfΣ) (Γ := Δ) (Γ' := Γ) (Δ := [])
  (s := arguments) substituted extended weakened) as converted.
 cbn [app_context subst_context literal_nat_type subst List.map] in converted.
 apply sq. refine {| worker_conversion_left := subst0 arguments left;
  worker_conversion_right := subst0 arguments right;worker_conversion_equation := converted |}.
 - unfold subst0;rewrite TemplateConversionTranslation.trans_subst;now rewrite erased_left.
 - unfold subst0;rewrite TemplateConversionTranslation.trans_subst;now rewrite erased_right.
Qed.

Context {md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)) (local : wf_local Σ Γ).
Definition arithmetic_worker_number n := Ast.tNat (mkInd key 0) (NatLit.of_N n).
Definition arithmetic_worker_next t := Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 []) [t].

Lemma arithmetic_worker_conversion_successor l r : l ≈ r ->
 arithmetic_worker_next l ≈ arithmetic_worker_next r.
Proof.
 intros [[left right equation le re]];apply sq.
 refine {| worker_conversion_left := literal_nat_next key left;
   worker_conversion_right := literal_nat_next key right |}.
 - exact (arithmetic_successor_congruence wfΣ view found Γ _ _ equation).
 - change (Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 []) [trans left] = arithmetic_worker_next l).
   now rewrite le.
 - change (Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 []) [trans right] = arithmetic_worker_next r).
   now rewrite re.
Qed.

Lemma arithmetic_worker_number_successor n :
 arithmetic_worker_next (arithmetic_worker_number n) ≈ arithmetic_worker_number (N.succ n).
Proof.
 apply sq. refine {| worker_conversion_left := literal_nat_next key (fuel_number n);
   worker_conversion_right := fuel_number (N.succ n) |}.
 - exact (fuel_successor_conversion wfΣ local view found n).
 - reflexivity.
 - reflexivity.
Qed.
End Conversion.

(** Convert an executed open certificate, at actual typed arguments, to the
    erased relation. Squashed acceptance can be eliminated in this Prop-valued
    conclusion; no unsquashed pointwise oracle is required. *)
Lemma arithmetic_worker_checked_conversion
 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key context lhs rhs}
 (certificate : arithmetic_worker_equation_certificate (Σ := Σ) (key := key) context lhs rhs)
 Γ arguments : wf_local Σ Γ ->
 well_subst Σ (checked_worker_context _ _ _ certificate) (arguments ⋅n ids) Γ ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (map trans arguments) 0 lhs) (Ast.subst (map trans arguments) 0 rhs).
Proof.
 intros local typed_arguments.
 pose proof (arithmetic_worker_certificate_substitution_erasure certificate arguments) as [le re].
 pose proof (arithmetic_worker_certificate_instance wfΣ certificate Γ (arguments ⋅n ids)
  local typed_arguments) as converted.
 rewrite <- !subst0_inst in converted.
 apply sq. refine {| worker_conversion_left := subst0 arguments (checked_worker_left _ _ _ certificate);
   worker_conversion_right := subst0 arguments (checked_worker_right _ _ _ certificate);
   worker_conversion_equation := converted |};assumption.
Qed.

Lemma arithmetic_worker_argument_conversion
 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) Γ context key body raw_body arguments arguments' :
 wf_local Σ Γ -> typing Σ context body (literal_nat_type key) -> trans body = raw_body ->
 conv_subslet (Σ := Σ) Γ arguments arguments' context ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (map trans arguments) 0 raw_body)
  (Ast.subst (map trans arguments') 0 raw_body).
Proof.
 intros local typed erased related.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local typed) as typed_here.
 pose proof (typing_subst_congr_list (wfΣ := wfΣ) local related typed_here) as converted.
 change (convSpec0 typing Σ Γ (subst0 arguments body) (subst0 arguments' body)
  (literal_nat_type key)) in converted.
 apply sq. refine {| worker_conversion_left := subst0 arguments body;
  worker_conversion_right := subst0 arguments' body;worker_conversion_equation := converted |};
  unfold subst0;rewrite TemplateConversionTranslation.trans_subst;now rewrite erased.
Qed.

Lemma arithmetic_worker_checked_frame
 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key boolean}
 raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate (Σ := Σ) (key := key) (boolean := boolean)
  raw_negate raw_positive raw_negative raw_body)
 bit raw_proof Γ P b map_yes map_no yes no :
 arithmetic_frame_boundary_certificate raw_negate raw_positive raw_negative raw_body certificate bit raw_proof ->
 wf_local Σ Γ ->
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
  (arithmetic_boolean_frame_context key boolean (checked_frame_negate _ _ _ _ certificate)
   (checked_frame_positive _ _ _ _ certificate) (checked_frame_negative _ _ _ _ certificate)) ->
 convSpec0 typing Σ Γ b (arithmetic_boolean boolean bit) (literal_nat_type boolean) ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (map trans [no;yes;map_no;map_yes;b;P]) 0 raw_body)
  (Ast.subst (map trans [no;yes;map_no;map_yes;P]) 0
   (Ast.mkApps (Ast.tRel (if bit then 1 else 0)) [raw_proof])).
Proof.
 intros checked local arguments comparison.
 destruct (arithmetic_checked_frame_data_conversion wfΣ raw_negate raw_positive raw_negative raw_body
  certificate bit raw_proof Γ P b map_yes map_no yes no checked local arguments comparison)
  as [[proof [proof_erased equation]]].
 apply sq. refine {| worker_conversion_left := subst0 [no;yes;map_no;map_yes;b;P]
   (checked_frame_body _ _ _ _ certificate);
  worker_conversion_right := subst0 [no;yes;map_no;map_yes;P]
   (arithmetic_proof_apply key
    (arithmetic_frame_handler_domain boolean (checked_frame_negate _ _ _ _ certificate) bit)
    (arithmetic_frame_handler key boolean (checked_frame_negate _ _ _ _ certificate) bit) proof);
  worker_conversion_equation := equation |}.
 - unfold subst0. rewrite TemplateConversionTranslation.trans_subst.
   now rewrite (proj2 (proj2 (proj2 (checked_frame_erasures _ _ _ _ certificate)))).
 - unfold subst0. rewrite TemplateConversionTranslation.trans_subst.
   f_equal. change (Ast.mkApps (Ast.tRel (if bit then 1 else 0)) [trans proof] =
    Ast.mkApps (Ast.tRel (if bit then 1 else 0)) [raw_proof]).
   now rewrite proof_erased.
Qed.

(** Private worker contracts use propositions: accepted equation certificates
    and their typed witnesses stay squashed. Registration must derive these
    contracts from the actual implementation; no operation is enabled here. *)
Section Workers.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {Γ : context} {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)) (local : wf_local Σ Γ)
 (bound_proof : N -> N -> Ast.term -> Prop)
 (worker : N -> N -> Ast.term -> Ast.term) (divisor : N).
Local Open Scope N_scope.
Local Notation "l ≈ r" := (arithmetic_worker_conversion Σ Γ key l r) (at level 70).
Local Abbreviation number := (@arithmetic_worker_number key).
Local Abbreviation next := (@arithmetic_worker_next key).

Definition arithmetic_erased_division_steps : Prop :=
 forall fuel x proof, 0 < divisor -> x < N.succ fuel -> bound_proof x (N.succ fuel) proof ->
 if N.leb divisor x then
  exists recursive_proof, bound_proof (x-divisor) fuel recursive_proof /\
   worker (N.succ fuel) x proof ≈ next (worker fuel (x-divisor) recursive_proof)
 else worker (N.succ fuel) x proof ≈ number 0.

Definition arithmetic_erased_remainder_steps : Prop :=
 forall fuel x proof, 0 < divisor -> x < N.succ fuel -> bound_proof x (N.succ fuel) proof ->
 if N.leb divisor x then
  exists recursive_proof, bound_proof (x-divisor) fuel recursive_proof /\
   worker (N.succ fuel) x proof ≈ worker fuel (x-divisor) recursive_proof
 else worker (N.succ fuel) x proof ≈ number x.

Theorem arithmetic_erased_division_correct : arithmetic_erased_division_steps ->
 forall fuel x proof, 0 < divisor -> x < fuel -> bound_proof x fuel proof ->
 worker fuel x proof ≈ number (x/divisor).
Proof.
 intros steps fuel;induction fuel using N.peano_ind;intros x proof positive bounded typed.
 - exfalso;lia.
 - pose proof (steps fuel x proof positive bounded typed) as step.
   destruct (N.leb divisor x) eqn:ordered.
   + apply N.leb_le in ordered. destruct step as [recursive_proof [recursive_typed first]].
     pose proof (IHfuel (x-divisor) recursive_proof positive ltac:(nia) recursive_typed) as rest.
     eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact first|].
     eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison).
     * exact (arithmetic_worker_conversion_successor wfΣ view found _ _ rest).
     * rewrite <- (quotient_subtract_once x divisor positive ordered).
       exact (arithmetic_worker_number_successor wfΣ view found local ((x-divisor)/divisor)).
   + apply N.leb_gt in ordered. rewrite (N.div_small x divisor ordered). exact step.
Qed.

Theorem arithmetic_erased_remainder_correct : arithmetic_erased_remainder_steps ->
 forall fuel x proof, 0 < divisor -> x < fuel -> bound_proof x fuel proof ->
 worker fuel x proof ≈ number (x mod divisor).
Proof.
 intros steps fuel;induction fuel using N.peano_ind;intros x proof positive bounded typed.
 - exfalso;lia.
 - pose proof (steps fuel x proof positive bounded typed) as step.
   destruct (N.leb divisor x) eqn:ordered.
   + apply N.leb_le in ordered. destruct step as [recursive_proof [recursive_typed first]].
     rewrite <- (remainder_subtract_once x divisor positive ordered).
     eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact first|].
     apply IHfuel;[exact positive|nia|exact recursive_typed].
   + apply N.leb_gt in ordered. rewrite (N.mod_small x divisor ordered). exact step.
Qed.
(** Entry certificates must supply the actual initial bound argument. The
    numerical bound follows independently from successor; no truth is inferred
    by inspecting that proof argument. *)
Lemma arithmetic_erased_division_entry entry :
 arithmetic_erased_division_steps ->
 (forall x, if N.eqb divisor 0 then entry x ≈ number 0 else
  exists proof, bound_proof x (N.succ x) proof /\
   entry x ≈ worker (N.succ x) x proof) ->
 forall x, entry x ≈ number (x/divisor).
Proof.
 intros steps entry_steps x. pose proof (entry_steps x) as starts.
 destruct (N.eqb divisor 0) eqn:zero.
 - apply N.eqb_eq in zero;rewrite zero,N.div_0_r;exact starts.
 - apply N.eqb_neq in zero;destruct starts as [proof [typed first]].
   eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact first|].
   exact (arithmetic_erased_division_correct steps (N.succ x) x proof ltac:(lia) ltac:(lia) typed).
Qed.

Lemma arithmetic_erased_remainder_entry entry :
 arithmetic_erased_remainder_steps ->
 (forall x, if N.eqb divisor 0 then entry x ≈ number x else
  exists proof, bound_proof x (N.succ x) proof /\
   entry x ≈ worker (N.succ x) x proof) ->
 forall x, entry x ≈ number (x mod divisor).
Proof.
 intros steps entry_steps x. pose proof (entry_steps x) as starts.
 destruct (N.eqb divisor 0) eqn:zero.
 - apply N.eqb_eq in zero;rewrite zero,N.mod_0_r;exact starts.
 - apply N.eqb_neq in zero;destruct starts as [proof [typed first]].
   eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact first|].
   exact (arithmetic_erased_remainder_correct steps (N.succ x) x proof ltac:(lia) ltac:(lia) typed).
Qed.

Lemma arithmetic_worker_conversion_typed_result source raw value :
 typing Σ Γ source (literal_nat_type key) -> trans source = raw -> raw ≈ number value ->
 ∥ convSpec0 typing Σ Γ source (tNat (mkInd key 0) (NatLit.of_N value)) (literal_nat_type key) ∥.
Proof.
 intros typed erased converted.
 eapply (arithmetic_worker_conversion_realize wfΣ hInj hHeads hNorm hComparison);
 [exact converted|exact typed| |exact erased|reflexivity].
 exact (type_Nat Σ Γ key (NatLit.of_N value) md view local found).
Qed.

End Workers.

Section HandlerBeta.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

(** A data-valued handler may consume an opaque SProp argument. Only the
    surrounding Nat-valued lambda is reduced; the proof is substituted, never
    inspected or reduced. This is the beta step after finite-frame selection. *)
Lemma arithmetic_worker_handler_beta Γ P body proof :
 typing Σ Γ P (tSort sSProp) ->
 typing Σ (Γ ,, vass arithmetic_proof_binder sSProp P) body (literal_nat_type key) ->
 typing Σ Γ proof P ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.mkApps (Ast.tLambda arithmetic_proof_binder (trans P) (trans body)) [trans proof])
  (Ast.subst [trans proof] 0 (trans body)).
Proof.
 intros source typed argument.
 pose proof (arithmetic_proof_context Γ P source) as local.
 pose proof (literal_rule_type_typing _ key md view local found) as result_sorted.
 assert (function : typing Σ Γ
   (tLambda arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key) body)
   (tProd arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key))).
 { apply type_Lambda;[now apply arithmetic_proof_domain|exact result_sorted|exact typed]. }
 assert (converted : convSpec0 typing Σ Γ
   (tApp arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key)
     (tLambda arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key) body) proof)
   (body{0:=proof}) (literal_nat_type key)).
 { change (convSpec0 typing Σ Γ
   (tApp arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key)
     (tLambda arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key) body) proof)
   (body{0:=proof}) ((literal_nat_type key){0:=proof})).
   apply conv_beta;[now apply arithmetic_proof_domain|exact result_sorted|exact typed|exact argument|exact function]. }
 apply sq;refine {| worker_conversion_equation := converted |};[reflexivity|].
 exact (TemplateConversionTranslation.trans_subst body [proof] 0).
Qed.
End HandlerBeta.
