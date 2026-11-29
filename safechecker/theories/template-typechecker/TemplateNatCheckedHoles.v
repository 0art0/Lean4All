(* Distributed under the terms of the MIT license. *)
(** Checked arithmetic holes.  A candidate abstraction is never evidence:
    reconstruct the original syntax, certify the closed atom and type-check
    the body at the original carrier before applying substitution congruence.
    Failed nominations preserve the original term.  No proof is evaluated. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICClosedTyp PCUICSubstCongr PCUICLiftSubst PCUICConversionBoundary PCUICContextConversionTyp.
Section TypedHole.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma checked_typed_hole Γ (na : aname) s A body target x y :
 Σ ⨾ Γ ,, vass na s A ⊢ body : tInd target [] [] ->
 Σ ⨾ Γ ⊢ x : A -> Σ ⨾ Γ ⊢ y : A ->
 Σ ⨾ Γ ⊢ x ≡ y : A ->
 Σ ⨾ Γ ⊢ body {0 := x} ≡ body {0 := y} : tInd target [] [].
Proof.
 intros hb hx hy converted.
 assert (related : conv_subslet (Σ := Σ) Γ [x] [y] [vass na s A]).
 { refine (conv_subslet_ass Γ [] [] [] na s A x y (conv_subslet_nil Γ) _ _ _);
   rewrite subst_empty; assumption. }
 pose proof (typing_subst_congr_list (wfΣ := wfΣ) (typing_wf_local hx) related hb) as result.
 exact result.
Qed.
Lemma checked_let_hole Γ (na : aname) s A body target x y :
 Σ ⨾ Γ ⊢ A : tSort s ->
 relevance_of_sort s = na.(binder_relevance) ->
 Σ ⨾ Γ ,, vdef na s x A ⊢ body : tInd target [] [] ->
 Σ ⨾ Γ ⊢ x : A -> Σ ⨾ Γ ⊢ y : A ->
 Σ ⨾ Γ ⊢ x ≡ y : A ->
 Σ ⨾ Γ ⊢ body {0 := x} ≡ body {0 := y} : tInd target [] [].
Proof.
 intros sorted relevance hb hx hy converted.
 pose proof (local := typing_wf_local hx).
 assert (extended : wf_local Σ (Γ ,, vdef na s y A)).
 { apply (All_local_env_snoc local). cbn.
   refine (hy, (s; (sorted, box (conj eq_refl _)))) . exact relevance. }
 assert (contexts : conv_ctx Σ (Γ ,, vdef na s y A) (Γ ,, vdef na s x A)).
 { constructor; [exact (conv_ctx_refl local)|].
   eapply all_decls_alpha_vdef.
   - reflexivity.
   - reflexivity.
   - split; [now apply conv_Sym|exact hx].
   - split; [apply conv_Refl; exact sorted|exact sorted]. }
 assert (related : conv_subslet2 (Σ := Σ) Γ [subst0 [] x] [subst0 [] y]
    [vdef na s x A] [vdef na s y A]).
 { refine (conv_subslet2_def Γ [] [] [] [] na na s s A A x y
     (conv_subslet2_nil Γ) _ _ _); rewrite !subst_empty; assumption. }
 rewrite !subst_empty in related.
 exact (typing_subst_congr_list2 (wfΣ := wfΣ) (Γ := Γ)
   (Δ := [vdef na s x A]) (Δ' := [vdef na s y A]) local extended contexts related hb).
Qed.
Lemma checked_let_hole_at Γ (na : aname) s A body T x y :
 Σ ⨾ Γ ⊢ A : tSort s ->
 relevance_of_sort s = na.(binder_relevance) ->
 Σ ⨾ Γ ,, vdef na s x A ⊢ body : lift0 1 T ->
 Σ ⨾ Γ ⊢ x : A -> Σ ⨾ Γ ⊢ y : A ->
 Σ ⨾ Γ ⊢ x ≡ y : A ->
 Σ ⨾ Γ ⊢ body {0 := x} ≡ body {0 := y} : T.
Proof.
 intros sorted relevance hb hx hy converted.
 pose proof (local := typing_wf_local hx).
 assert (extended : wf_local Σ (Γ ,, vdef na s y A)).
 { apply (All_local_env_snoc local). cbn.
   refine (hy, (s; (sorted, box (conj eq_refl _)))) . exact relevance. }
 assert (contexts : conv_ctx Σ (Γ ,, vdef na s y A) (Γ ,, vdef na s x A)).
 { constructor; [exact (conv_ctx_refl local)|].
   eapply all_decls_alpha_vdef.
   - reflexivity.
   - reflexivity.
   - split; [now apply conv_Sym|exact hx].
   - split; [apply conv_Refl; exact sorted|exact sorted]. }
 assert (related : conv_subslet2 (Σ := Σ) Γ [subst0 [] x] [subst0 [] y]
    [vdef na s x A] [vdef na s y A]).
 { refine (conv_subslet2_def Γ [] [] [] [] na na s s A A x y
     (conv_subslet2_nil Γ) _ _ _); rewrite !subst_empty; assumption. }
 rewrite !subst_empty in related.
 pose proof (typing_subst_congr_list2 (wfΣ := wfΣ) (Γ := Γ)
   (Δ := [vdef na s x A]) (Δ' := [vdef na s y A]) local extended contexts related hb) as result.
 rewrite (simpl_subst_k [x] T 0 1 eq_refl) in result. exact result.
Qed.
Lemma checked_typed_hole_at Γ (na : aname) s A body T x y :
 Σ ⨾ Γ ,, vass na s A ⊢ body : lift0 1 T ->
 Σ ⨾ Γ ⊢ x : A -> Σ ⨾ Γ ⊢ y : A -> Σ ⨾ Γ ⊢ x ≡ y : A ->
 Σ ⨾ Γ ⊢ body {0 := x} ≡ body {0 := y} : T.
Proof.
 intros hb hx hy converted.
 assert (related : conv_subslet (Σ := Σ) Γ [x] [y] [vass na s A]).
 { refine (conv_subslet_ass Γ [] [] [] na s A x y (conv_subslet_nil Γ) _ _ _);
   rewrite subst_empty; assumption. }
 pose proof (typing_subst_congr_list (wfΣ := wfΣ) (typing_wf_local hx) related hb) as result.
 rewrite (simpl_subst_k [x] T 0 1 eq_refl) in result. exact result.
Qed.
End TypedHole.

(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICPrimitiveFree PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatLiteralInversion PCUICNatLiteralInjectivity PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality
 TemplateNatBooleanType TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateNatBooleanFrameValidation TemplateNatArithmeticValidation TemplateNatArithmeticBackend
 TemplateNatCheckedNumeral TemplateNatArithmeticEvaluator TemplateCertifiedStrategy TemplateNatOracleRegistry
 TemplateNatLocalBooleanHeadProposal.
From MetaRocq.PCUIC Require Import PCUICNatBoolean PCUICNatBooleanInjectivity.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement OracleWhnfEvaluator OracleNatSpine OracleNatRule.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateNatOracleProposal TemplateNatBooleanHead TemplateNatZeroHead TemplateConversionHeadRanks.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.

From MetaRocq.PCUIC.Conversion Require Import PCUICConstructorObserver PCUICNormalComparisonSteps PCUICNormalSound.
From Equations.Prop Require Import DepElim.

From MetaRocq.SafeChecker Require Import TemplateConversionVerdicts.
Definition hole_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition generic_hole_step (atom_check : Ast.term -> partial (option (inductive * NatLit.natlit))) declarations universes valid_sort valid_instance guard
 nat target context raw atom body : partial (option Ast.term) :=
 if Ast.closedn 0 atom && eqb_template_term (Ast.subst [atom] 0 body) raw then
 direct_bind (atom_check atom)
   (fun result => let '(ind,value) := result in
    if eqb ind nat then direct_bind
     (arithmetic_guarded_term_check declarations universes valid_sort valid_instance guard target
       (Ast.Env.vass hole_name (Ast.tInd nat []) :: context) body)
     (fun _ => p_ret (Some (Ast.subst [Ast.tNat nat value] 0 body)))
    else p_ret None)
 else p_ret None.

Fixpoint generic_hole_fold (atom_check : Ast.term -> partial (option (inductive * NatLit.natlit))) declarations universes valid_sort valid_instance guard nat target context
 (make_body : Ast.term -> Ast.term -> Ast.term) (atoms : list Ast.term) (raw : Ast.term) : partial Ast.term :=
 match atoms with
 | [] => p_ret raw
 | atom :: rest => p_bind
   (generic_hole_step atom_check declarations universes valid_sort valid_instance guard nat target context raw atom (make_body raw atom))
   (fun result => generic_hole_fold atom_check declarations universes valid_sort valid_instance guard nat target context
     make_body rest (match result with Some cooked => cooked | None => raw end))
 end.

From MetaRocq.PCUIC Require Import PCUICWeakeningTyp.
Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (valid_sort : Sort.t -> bool) (valid_instance : _ -> _ -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall uctx u, valid_instance uctx u = true <->
    consistent_instance_ext Σ uctx u)
  (validate : Ast.Env.context -> partial (option unit))
  (validated : forall raw, validate raw ↦ Some tt ->
    ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥)
  (validate_total : forall raw, exists result, validate raw ↦ result)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).
Context (atom_check : Ast.term -> partial (option (inductive * NatLit.natlit)))
 (atom_sound : forall raw ind value, atom_check raw ↦ Some (ind,value) ->
   arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal raw) ind value)
 (atom_total : forall raw, exists result, atom_check raw ↦ result).


Lemma generic_hole_step_sound (nat_key : kername) Γ T s target raw atom body result :
 wf_local Σ Γ -> Σ ⨾ Γ ⊢ T : tSort s -> trans T = Ast.tInd target [] ->
 generic_hole_step atom_check declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd nat_key 0) target (trans_local Γ) raw atom body ↦ Some result ->
 ∥ ∑ left right, (Σ ⨾ Γ ⊢ left : T) * (Σ ⨾ Γ ⊢ right : T) *
   (Σ ⨾ Γ ⊢ left ≡ right : T) * (trans left = raw) * (trans right = result) ∥.
Proof.
 intros local sorted_target erased_target run.
 unfold generic_hole_step in run.
 destruct (Ast.closedn 0 atom && eqb_template_term (Ast.subst [atom] 0 body) raw) eqn:eligible;
  [|apply arithmetic_validation_return_inv in run; discriminate].
 apply Bool.andb_true_iff in eligible as [closed reconstructed].
 destruct (eqb_template_term_spec (Ast.subst [atom] 0 body) raw) as [reconstructed_eq|different]; [clear reconstructed; rename reconstructed_eq into reconstructed|discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ run) as [[[ind value]|] [evaluated rest]];
  [|apply arithmetic_validation_return_inv in rest; discriminate].
 destruct (eqb ind (mkInd nat_key 0)) eqn:family;
  [|apply arithmetic_validation_return_inv in rest; discriminate].
 apply eqb_eq in family. subst ind.
 unfold direct_bind in rest.
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[]|] [checked finished]];
  [|apply arithmetic_validation_return_inv in finished; discriminate].
 apply arithmetic_validation_return_inv in finished. inversion finished; subst result.
 pose proof (atom_sound _ _ _ evaluated) as correct.
 destruct (arithmetic_value_in_context wfΣ (arithmetic_size_literal atom) _ value Γ correct local)
   as [[source [[typed_source erased_source] converted_source]]].
 cbn [arithmetic_expression_raw] in erased_source.
 pose proof ((conv_typing wfΣ _ _ _ _ converted_source).2) as typed_literal.
 destruct (literal_typed_metadata Σ Γ (tNat (mkInd nat_key 0) value)
   (literal_nat_type nat_key) typed_literal) as [md [[view found] member]].
 pose proof (literal_rule_type_typing Γ nat_key md view local found) as nat_sorted.
 assert (extended : wf_local Σ (Γ ,, vass hole_name Sort.type1 (literal_nat_type nat_key))).
 { apply (All_local_env_snoc local). cbn. exact (tt, (Sort.type1; (nat_sorted, box (conj eq_refl eq_refl)))). }
 pose proof (weakened := weakening (gcc := gcc) Σ Γ [vass hole_name Sort.type1 (literal_nat_type nat_key)]
   T (tSort s) wfΣ extended sorted_target).
 change (Σ ⨾ Γ ,, vass hole_name Sort.type1 (literal_nat_type nat_key) ⊢ lift0 1 T : tSort s) in weakened.
 assert (erased_weakened : trans (lift0 1 T) = Ast.tInd target []).
 { rewrite trans_lift, erased_target. reflexivity. }
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 pose proof (inferred := arithmetic_guarded_frame_infer_correct wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances guard guard_valid _ body extended).
 pose proof (accepted := direct_check_correct wfΣ hInj hNorm hComparison environment comparison
  _ _ _ _ _ weakened inferred).
 rewrite erased_weakened in accepted.
 destruct accepted as [answer [ran spec]].
 pose proof (direct_hasdef_unique _ _ _ checked ran) as same_answer. subst answer.
 destruct spec as [[source_body [typed_body erased_body]]].
 assert (conversion : Σ ⨾ Γ ⊢ source_body {0 := source} ≡
   source_body {0 := tNat (mkInd nat_key 0) value} : T).
 { eapply checked_typed_hole_at; eauto. }
 destruct (conv_typing wfΣ _ _ _ _ conversion) as [typed_left typed_right].
 apply sq. exists (source_body {0 := source}), (source_body {0 := tNat (mkInd nat_key 0) value}).
 repeat split; try assumption.

 - change (trans (subst [source] 0 source_body) = raw).
   rewrite (TemplateConversionTranslation.trans_subst source_body [source] 0).
   cbn [map]. rewrite erased_body, erased_source. exact reconstructed.
 - change (trans (subst [tNat (mkInd nat_key 0) value] 0 source_body) = Ast.subst [Ast.tNat (mkInd nat_key 0) value] 0 body).
   rewrite (TemplateConversionTranslation.trans_subst source_body [tNat (mkInd nat_key 0) value] 0).
   cbn [map]. rewrite erased_body. reflexivity.
Qed.
Lemma generic_hole_step_total Γ T s (nat_key : kername) target raw atom body :
 wf_local Σ Γ -> Σ ⨾ Γ ⊢ T : tSort s -> trans T = Ast.tInd target [] ->
 exists result, generic_hole_step atom_check declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd nat_key 0) target (trans_local Γ) raw atom body ↦ result.
Proof.
 intros local sorted_target erased_target. unfold generic_hole_step.
 destruct (Ast.closedn 0 atom && eqb_template_term (Ast.subst [atom] 0 body) raw) eqn:eligible;
  [|exists None; apply hasdef_ret].
 destruct (atom_total atom) as [answer evaluated].
 destruct answer as [[ind value]|]; [|exists None; now apply direct_bind_none].
 destruct (eqb ind (mkInd nat_key 0)) eqn:family.
 2: { exists None. eapply direct_bind_some; [exact evaluated|]. cbn. rewrite family. apply hasdef_ret. }
 apply eqb_eq in family. subst ind.
 pose proof (atom_sound _ _ _ evaluated) as correct.
 destruct (arithmetic_value_in_context wfΣ (arithmetic_size_literal atom) _ value Γ correct local)
   as [[source [[typed_source erased_source] converted_source]]].

 pose proof ((conv_typing wfΣ _ _ _ _ converted_source).2) as typed_literal.
 destruct (literal_typed_metadata Σ Γ (tNat (mkInd nat_key 0) value)
   (literal_nat_type nat_key) typed_literal) as [md [[view found] member]].
 pose proof (literal_rule_type_typing Γ nat_key md view local found) as nat_sorted.
 assert (extended : wf_local Σ (Γ ,, vass hole_name Sort.type1 (literal_nat_type nat_key))).
 { apply (All_local_env_snoc local). cbn. exact (tt, (Sort.type1; (nat_sorted, box (conj eq_refl eq_refl)))). }
 pose proof (weakened := weakening (gcc := gcc) Σ Γ [vass hole_name Sort.type1 (literal_nat_type nat_key)]
   T (tSort s) wfΣ extended sorted_target).
 change (Σ ⨾ Γ ,, vass hole_name Sort.type1 (literal_nat_type nat_key) ⊢ lift0 1 T : tSort s) in weakened.
 assert (erased_weakened : trans (lift0 1 T) = Ast.tInd target []).
 { rewrite trans_lift, erased_target. reflexivity. }
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 pose proof (inferred := arithmetic_guarded_frame_infer_correct wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances guard guard_valid _ body extended).

 pose proof (accepted := direct_check_correct wfΣ hInj hNorm hComparison environment comparison
  _ _ _ _ _ weakened inferred).
 rewrite erased_weakened in accepted. destruct accepted as [answer [ran spec]].
 exists (match answer with Some _ => Some (Ast.subst [Ast.tNat (mkInd nat_key 0) value] 0 body) | None => None end).
 eapply direct_bind_some; [exact evaluated|].
 cbn beta iota zeta. rewrite eqb_refl. destruct answer as [[]|].
 - eapply direct_bind_some; [exact ran|]. apply hasdef_ret.
 - apply direct_bind_none. exact ran.
Qed.
Lemma generic_hole_fold_total Γ T s (nat_key : kername) target make_body atoms raw :
 wf_local Σ Γ -> Σ ⨾ Γ ⊢ T : tSort s -> trans T = Ast.tInd target [] ->
 exists cooked, generic_hole_fold atom_check declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd nat_key 0) target (trans_local Γ) make_body atoms raw ↦ cooked.
Proof.
 intros local sorted_target erased_target. revert raw.
 induction atoms as [|atom rest IH]; intros raw; cbn [generic_hole_fold].
 - exists raw. apply hasdef_ret.
 - destruct (generic_hole_step_total Γ T s nat_key target raw atom (make_body raw atom)
    local sorted_target erased_target) as [result ran].
   destruct (IH (match result with Some cooked => cooked | None => raw end)) as [cooked finished].
   exists cooked. eapply hasdef_bind; eassumption.
Qed.

Lemma generic_hole_fold_sound Γ T s (nat_key : kername) target make_body atoms raw cooked source :
 wf_local Σ Γ -> Σ ⨾ Γ ⊢ T : tSort s -> trans T = Ast.tInd target [] ->
 Σ ⨾ Γ ⊢ source : T -> trans source = raw ->
 generic_hole_fold atom_check declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd nat_key 0) target (trans_local Γ) make_body atoms raw ↦ cooked ->
 ∥ ∑ destination, (Σ ⨾ Γ ⊢ destination : T) * (Σ ⨾ Γ ⊢ source ≡ destination : T) *
    (trans destination = cooked) ∥.
Proof.
 intros local sorted_target erased_target. revert raw cooked source.
 induction atoms as [|atom rest IH]; intros raw cooked source typed erased observed; cbn [generic_hole_fold] in observed.
 - apply arithmetic_validation_return_inv in observed. subst cooked.
   apply sq. exists source. repeat split; try assumption. now apply conv_Refl.
 - destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[result|] [ran finished]].
   2: { eapply IH; eassumption. }
   destruct (generic_hole_step_sound nat_key Γ T s target raw atom (make_body raw atom) result
     local sorted_target erased_target ran) as [[left [right [[[[tl tr] conversion] el] er]]]].
   assert (same_erasure : trans source = trans left) by (rewrite erased, el; reflexivity).
   destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
     same_erasure typed tl (PCUICConversionChain.chain_nil _ _ _)) as [bridge].
   destruct (IH result cooked right tr er finished) as [[destination [[td continued] ed]]].
   apply sq. exists destination. repeat split; try assumption.
   eapply conv_Trans; [exact (typing_closed_context typed)|exact bridge|].
   eapply conv_Trans; [exact (typing_closed_context typed)|exact conversion|exact continued].
Qed.
End Correctness.
