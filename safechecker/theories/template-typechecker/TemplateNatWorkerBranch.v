(* Distributed under the terms of the MIT license. *)
(** Extract the actual selected data handler and its independently typed opaque
    argument from a certified finite decision frame. Neither the proof's body
    nor its existence establishes a numerical inequality. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSubstitution PCUICSubslet
 PCUICSubstCongr PCUICContextConversionTyp PCUICWeakeningTyp PCUICClosed PCUICClosedTyp PCUICLiftSubst PCUICSigmaCalculus
 PCUICNatBooleanFrame PCUICNatBooleanFrameTransport PCUICNatBoolean PCUICNatChoice PCUICNatContinuations
 PCUICNatLiteralSyntax PCUICNatArithmetic PCUICNatLiteralShape.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanFrameValidation
 TemplateNatWorkerConversion TemplateNatWorkerCodes TemplateConversionFoundations.
Local Open Scope type_scope.

Lemma arithmetic_worker_frame_domain_instance boolean negate bit P map_yes map_no yes no :
 closedn 0 negate ->
 subst0 [no;yes;map_no;map_yes;P] (arithmetic_frame_handler_domain boolean negate bit) =
 if bit then P else arithmetic_code_apply (tSort sSProp) negate P.
Proof.
 intros closed;rewrite (arithmetic_frame_handler_domain_closed boolean negate bit closed).
 destruct bit;[change (lift0 0 P = P);apply lift0_p|].
 assert (unchanged : subst0 [no;yes;map_no;map_yes;P] negate = negate)
  by exact (subst_closedn _ _ _ closed).
 change (tApp arithmetic_binder Sort.type1 Sort.type1 (tSort sSProp) (tSort sSProp)
   (subst0 [no;yes;map_no;map_yes;P] negate) (lift0 0 P) =
   arithmetic_code_apply (tSort sSProp) negate P).
 now rewrite unchanged,lift0_p.
Qed.

Lemma arithmetic_worker_continuation_instance key arguments domain :
 subst0 arguments (arithmetic_continuation_type key domain) =
 arithmetic_continuation_type key (subst0 arguments domain).
Proof. reflexivity. Qed.

Lemma arithmetic_worker_frame_handler_instance key boolean negate bit P map_yes map_no yes no :
 subst0 [no;yes;map_no;map_yes;P] (arithmetic_frame_handler key boolean negate bit) =
 if bit then yes else no.
Proof. destruct bit;[change (lift0 0 yes = yes)|change (lift0 0 no = no)];apply lift0_p. Qed.

Section Selection.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key boolean : kername}
 {raw_negate raw_positive raw_negative raw_body}
 (certificate : arithmetic_frame_body_certificate (Σ := Σ) (key := key) (boolean := boolean)
   raw_negate raw_positive raw_negative raw_body).
Let nt := checked_frame_negate _ _ _ _ certificate.
Let pt := checked_frame_positive _ _ _ _ certificate.
Let qt := checked_frame_negative _ _ _ _ certificate.
Let body := checked_frame_body _ _ _ _ certificate.

Theorem arithmetic_worker_frame_selected Γ P b bit map_yes map_no yes no raw_proof :
 arithmetic_frame_boundary_certificate (Σ := Σ) (key := key) (boolean := boolean)
  raw_negate raw_positive raw_negative raw_body certificate bit raw_proof ->
 wf_local Σ Γ ->
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
   (arithmetic_boolean_frame_context key boolean nt pt qt) ->
 convSpec0 typing Σ Γ b (arithmetic_boolean boolean bit) (literal_nat_type boolean) ->
 ∥ ∑ argument,
    typing Σ Γ argument (if bit then P else arithmetic_code_apply (tSort sSProp) nt P) *
    (trans argument = Ast.subst (List.map trans [no;yes;map_no;map_yes;P]) 0 raw_proof) *
    arithmetic_worker_conversion Σ Γ key
     (Ast.subst (List.map trans [no;yes;map_no;map_yes;b;P]) 0 raw_body)
     (Ast.mkApps (trans (if bit then yes else no)) [trans argument]) ∥.
Proof.
 intros checked local arguments comparison.
 destruct checked as [proof [[proof_typed proof_erased] equation]].
 pose proof (checked_frame_body_typed _ _ _ _ certificate) as body_typed.
 pose proof (arithmetic_frame_boolean_arguments wfΣ Γ key boolean nt pt qt
   P b bit map_yes map_no yes no local (typing_wf_local body_typed) arguments comparison) as related.
 pose proof (arithmetic_frame_boundary_arguments Γ key boolean nt pt qt
   P bit map_yes map_no yes no (conv_subslet_right related)) as boundary_arguments.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local proof_typed) as proof_here.
 pose proof (substitution (wfΣ := wfΣ) (Γ := Γ)
   (Γ' := arithmetic_boolean_boundary_context key boolean nt pt qt bit) (Δ := [])
   (s := [no;yes;map_no;map_yes;P]) (t := proof)
   (T := arithmetic_frame_handler_domain boolean nt bit)
   boundary_arguments proof_here) as typed_argument.
 cbn [subst_context app_context] in typed_argument.
 change (typing Σ Γ (subst0 [no;yes;map_no;map_yes;P] proof)
  (subst0 [no;yes;map_no;map_yes;P] (arithmetic_frame_handler_domain boolean nt bit))) in typed_argument.
 rewrite (arithmetic_worker_frame_domain_instance boolean nt bit P map_yes map_no yes no
   (subject_closed (checked_frame_negate_typed _ _ _ _ certificate))) in typed_argument.
 pose proof (arithmetic_frame_converted_boundary wfΣ Γ key boolean nt pt qt
   body bit P b map_yes map_no yes no _ local body_typed arguments comparison equation) as converted.
 apply sq;exists (subst0 [no;yes;map_no;map_yes;P] proof).
 split;[split;[exact typed_argument|]|].
 - unfold subst0;rewrite TemplateConversionTranslation.trans_subst,proof_erased;reflexivity.
 - apply sq;refine {| worker_conversion_equation := converted |}.
   + unfold subst0;rewrite TemplateConversionTranslation.trans_subst.
     destruct (checked_frame_erasures _ _ _ _ certificate) as [_ [_ [_ erased]]].
     unfold body;now rewrite erased.
   + match goal with |- _ = ?expected => change (trans (subst0 [no;yes;map_no;map_yes;P]
       (arithmetic_proof_apply key (arithmetic_frame_handler_domain boolean nt bit)
        (arithmetic_frame_handler key boolean nt bit) proof)) = expected) end.
     unfold arithmetic_proof_apply,arithmetic_frame_handler,subst0;cbn [subst].
     destruct bit;cbn [trans].
     * change (Ast.mkApps (trans (lift0 0 yes)) [trans (subst0 [no;yes;map_no;map_yes;P] proof)] =
         Ast.mkApps (trans yes) [trans (subst0 [no;yes;map_no;map_yes;P] proof)]).
       now rewrite lift0_p.
     * change (Ast.mkApps (trans (lift0 0 no)) [trans (subst0 [no;yes;map_no;map_yes;P] proof)] =
         Ast.mkApps (trans no) [trans (subst0 [no;yes;map_no;map_yes;P] proof)]).
       now rewrite lift0_p.
Qed.
Theorem arithmetic_worker_frame_selected_typed Γ P b bit map_yes map_no yes no raw_proof :
 arithmetic_frame_boundary_certificate (Σ := Σ) (key := key) (boolean := boolean)
  raw_negate raw_positive raw_negative raw_body certificate bit raw_proof ->
 wf_local Σ Γ ->
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
   (arithmetic_boolean_frame_context key boolean nt pt qt) ->
 convSpec0 typing Σ Γ b (arithmetic_boolean boolean bit) (literal_nat_type boolean) ->
 let domain := if bit then P else arithmetic_code_apply (tSort sSProp) nt P in
 ∥ ∑ argument,
   (typing Σ Γ argument domain *
     (trans argument = Ast.subst (List.map trans [no;yes;map_no;map_yes;P]) 0 raw_proof)) *
   (typing Σ Γ domain (tSort sSProp) *
    typing Σ Γ (if bit then yes else no) (arithmetic_continuation_type key domain)) *
   arithmetic_worker_conversion Σ Γ key
    (Ast.subst (List.map trans [no;yes;map_no;map_yes;b;P]) 0 raw_body)
    (Ast.mkApps (trans (if bit then yes else no)) [trans argument]) ∥.
Proof.
 intros checked local arguments comparison;cbn zeta.
 pose proof checked as copy;destruct copy as [proof [[proof_typed proof_erased] equation]].
 pose proof (checked_frame_body_typed _ _ _ _ certificate) as body_typed.
 pose proof (arithmetic_frame_boolean_arguments wfΣ Γ key boolean nt pt qt
   P b bit map_yes map_no yes no local (typing_wf_local body_typed) arguments comparison) as related.
 pose proof (arithmetic_frame_boundary_arguments Γ key boolean nt pt qt
   P bit map_yes map_no yes no (conv_subslet_right related)) as boundary_arguments.
 pose proof (typing_wf_local proof_typed) as boundary_local.
 pose proof (arithmetic_frame_handler_domain_sort wfΣ (checked_frame_sprop _ _ _ _ certificate)
   key boolean nt pt qt bit (checked_frame_negate_typed _ _ _ _ certificate) boundary_local) as sorted.
 pose proof (arithmetic_boolean_frame_handler key boolean nt pt qt bit boundary_local) as handler.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local sorted) as sorted_here.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local handler) as handler_here.
 pose proof (substitution (wfΣ := wfΣ) (Γ := Γ)
  (Γ' := arithmetic_boolean_boundary_context key boolean nt pt qt bit) (Δ := [])
  (s := [no;yes;map_no;map_yes;P]) boundary_arguments sorted_here) as point_sorted.
 pose proof (substitution (wfΣ := wfΣ) (Γ := Γ)
  (Γ' := arithmetic_boolean_boundary_context key boolean nt pt qt bit) (Δ := [])
  (s := [no;yes;map_no;map_yes;P]) boundary_arguments handler_here) as point_handler.
 change (typing Σ Γ
   (subst0 [no;yes;map_no;map_yes;P] (arithmetic_frame_handler_domain boolean nt bit))
   (tSort sSProp)) in point_sorted.
 change (typing Σ Γ
   (subst0 [no;yes;map_no;map_yes;P] (arithmetic_frame_handler key boolean nt bit))
   (subst0 [no;yes;map_no;map_yes;P] (arithmetic_continuation_type key
     (arithmetic_frame_handler_domain boolean nt bit)))) in point_handler.
 rewrite arithmetic_worker_frame_handler_instance,arithmetic_worker_continuation_instance in point_handler.
 pose proof (arithmetic_worker_frame_domain_instance boolean nt bit P map_yes map_no yes no
   (subject_closed (checked_frame_negate_typed _ _ _ _ certificate))) as domain.
 rewrite domain in point_sorted,point_handler.
 destruct (arithmetic_worker_frame_selected Γ P b bit map_yes map_no yes no raw_proof
   checked local arguments comparison) as [[argument [[typed erased] converted]]].
 apply sq;exists argument;exact (((typed,erased),(point_sorted,point_handler)),converted).
Qed.

End Selection.

From MetaRocq.PCUIC Require Import PCUICAnnotatedCumulTyping PCUICConversionChain
 PCUICWfUniverses PCUICNatLiteralTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateConversionVerdicts.

Section Handler.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

(** Cached annotations of the independently inferred handler need not be the
    canonical annotations of the verified lambda. Typed erasure coherence
    connects them; beta reduces only the enclosing data-valued lambda. *)
Lemma arithmetic_worker_handler_erased_beta Γ P function body proof :
 typing Σ Γ P (tSort sSProp) ->
 typing Σ (Γ ,, vass arithmetic_proof_binder sSProp P) body (literal_nat_type key) ->
 typing Σ Γ function (arithmetic_continuation_type key P) ->
 typing Σ Γ proof P ->
 trans function = Ast.tLambda arithmetic_proof_binder (trans P) (trans body) ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.mkApps (trans function) [trans proof])
  (Ast.subst [trans proof] 0 (trans body)).
Proof.
 intros source typed function_typed argument erased.
 pose proof (arithmetic_proof_context Γ P source) as extended.
 pose proof (literal_rule_type_typing _ key md view extended found) as result_sorted.
 let canonical := constr:(tLambda arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key) body) in
 assert (lambda_typed : typing Σ Γ canonical (arithmetic_continuation_type key P)).
 { apply type_Lambda;[now apply arithmetic_proof_domain|exact result_sorted|exact typed]. }
 assert (same : trans function = trans
   (tLambda arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key) body)) by exact erased.
 destruct (template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
   same function_typed lambda_typed (chain_nil _ _ _)) as [functions].
 assert (congruent : convSpec0 typing Σ Γ
  (arithmetic_proof_apply key P function proof)
  (arithmetic_proof_apply key P
   (tLambda arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key) body) proof)
  (literal_nat_type key)).
 { change (convSpec0 typing Σ Γ
   (arithmetic_proof_apply key P function proof)
   (arithmetic_proof_apply key P
    (tLambda arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key) body) proof)
   ((literal_nat_type key){0:=proof})).
   apply conv_App.
   - reflexivity.
   - apply eq_sort_refl.
   - exact (typing_wf_sort wfΣ source).
   - apply eq_sort_refl.
   - apply wf_sort_type1.
   - now apply arithmetic_proof_domain.
   - now apply conv_Refl.
   - now apply conv_Refl.
   - exact functions.
   - now apply conv_Refl. }
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison).
 - apply sq;refine {| worker_conversion_equation := congruent |};reflexivity.
 - exact (arithmetic_worker_handler_beta view found Γ P body proof source typed argument).
Qed.
(** Transport both the handler and its opaque argument after a checked
    conversion of their proposition codes. The term itself stays unchanged. *)
Lemma arithmetic_worker_continuation_retype Γ P Q function proof :
 typing Σ Γ P (tSort sSProp) -> typing Σ Γ Q (tSort sSProp) ->
 convSpec0 typing Σ Γ P Q (tSort sSProp) ->
 typing Σ Γ function (arithmetic_continuation_type key P) -> typing Σ Γ proof P ->
 typing Σ Γ function (arithmetic_continuation_type key Q) * typing Σ Γ proof Q.
Proof.
 intros sortedP sortedQ codes function_typed argument.
 assert (products : convSpec0 typing Σ Γ
   (arithmetic_continuation_type key P) (arithmetic_continuation_type key Q) (tSort Sort.type1)).
 { change (convSpec0 typing Σ Γ
    (tProd arithmetic_proof_binder sSProp Sort.type1 P (literal_nat_type key))
    (tProd arithmetic_proof_binder sSProp Sort.type1 Q (literal_nat_type key))
    (tSort (Sort.sort_of_product sSProp Sort.type1))).
   apply conv_Prod.
   - reflexivity.
   - apply eq_sort_refl.
   - exact (typing_wf_sort wfΣ sortedQ).
   - apply eq_sort_refl.
   - apply wf_sort_type1.
   - now apply arithmetic_proof_domain.
   - exact codes.
   - apply conv_Refl;apply (literal_rule_type_typing _ key md view);
      [now apply arithmetic_proof_context|exact found]. }
 split.
 - eapply type_Conv;[exact function_typed| |exact products].
   exact (arithmetic_continuation_sorted view found Γ Q sortedQ).
 - eapply type_Conv;[exact argument|exact sortedQ|exact codes].
Qed.

(** A code conversion also transports the data-valued handler body under
    its proof binder. This handles beta-equivalent predicate presentations
    without reducing either old or new proof arguments. *)
Lemma arithmetic_worker_handler_body_context Γ P Q body :
 typing Σ Γ P (tSort sSProp) -> typing Σ Γ Q (tSort sSProp) ->
 convSpec0 typing Σ Γ P Q (tSort sSProp) ->
 typing Σ (Γ ,, vass arithmetic_proof_binder sSProp P) body (literal_nat_type key) ->
 typing Σ (Γ ,, vass arithmetic_proof_binder sSProp Q) body (literal_nat_type key).
Proof.
 intros sortedP sortedQ codes typed.
 assert (related : conv_ctx Σ
  (Γ ,, vass arithmetic_proof_binder sSProp Q)
  (Γ ,, vass arithmetic_proof_binder sSProp P)).
 { constructor;[apply conv_ctx_refl;exact (typing_wf_local sortedQ)|].
   apply all_decls_alpha_vass;[reflexivity|apply eq_sort_refl|].
   split;[now apply conv_Sym|exact sortedP]. }
 exact (context_conversion_typing (wfΣ := wfΣ) related
   (arithmetic_proof_context Γ Q sortedQ) typed).
Qed.

Theorem arithmetic_worker_frame_constant_branch Γ boolean
 raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate (Σ := Σ) (key := key) (boolean := boolean)
   raw_negate raw_positive raw_negative raw_body)
 P b bit map_yes map_no yes no raw_proof value :
 arithmetic_frame_boundary_certificate (Σ := Σ) (key := key) (boolean := boolean)
   raw_negate raw_positive raw_negative raw_body certificate bit raw_proof ->
 wf_local Σ Γ ->
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
  (arithmetic_boolean_frame_context key boolean
    (checked_frame_negate _ _ _ _ certificate)
    (checked_frame_positive _ _ _ _ certificate)
    (checked_frame_negative _ _ _ _ certificate)) ->
 convSpec0 typing Σ Γ b (arithmetic_boolean boolean bit) (literal_nat_type boolean) ->
 trans (if bit then yes else no) = Ast.tLambda arithmetic_proof_binder
  (trans (if bit then P else arithmetic_code_apply (tSort sSProp)
    (checked_frame_negate _ _ _ _ certificate) P)) (Ast.tNat (mkInd key 0) value) ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (List.map trans [no;yes;map_no;map_yes;b;P]) 0 raw_body)
  (Ast.tNat (mkInd key 0) value).
Proof.
 intros checked local arguments comparison handler_erased.
 destruct (arithmetic_worker_frame_selected_typed wfΣ certificate Γ P b bit
  map_yes map_no yes no raw_proof checked local arguments comparison)
  as [[proof [[[argument erased_argument] [domain_sorted handler_typed]] selected]]].
 pose proof (arithmetic_proof_context _ _ domain_sorted) as extended.
 assert (typed : typing Σ
   (Γ ,, vass arithmetic_proof_binder sSProp
    (if bit then P else arithmetic_code_apply (tSort sSProp)
      (checked_frame_negate _ _ _ _ certificate) P))
   (tNat (mkInd key 0) value) (literal_nat_type key))
   by exact (type_Nat Σ _ key value md view extended found).
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact selected|].
 exact (arithmetic_worker_handler_erased_beta Γ _ _ _ proof
   domain_sorted typed handler_typed argument handler_erased).
Qed.

(** A stopping branch remains valid when its actual proposition domain
    only converts to the canonical predicate. The code certificate must come
    from the frozen check; proof irrelevance cannot establish that certificate. *)
Theorem arithmetic_worker_frame_checked_constant Γ boolean
 raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate (Σ := Σ) (key := key) (boolean := boolean)
  raw_negate raw_positive raw_negative raw_body)
 P b bit map_yes map_no yes no raw_proof Q value :
 arithmetic_frame_boundary_certificate raw_negate raw_positive raw_negative raw_body certificate bit raw_proof ->
 wf_local Σ Γ ->
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
  (arithmetic_boolean_frame_context key boolean
    (checked_frame_negate _ _ _ _ certificate) (checked_frame_positive _ _ _ _ certificate)
    (checked_frame_negative _ _ _ _ certificate)) ->
 convSpec0 typing Σ Γ b (arithmetic_boolean boolean bit) (literal_nat_type boolean) ->
 typing Σ Γ Q (tSort sSProp) ->
 arithmetic_worker_codes_certificate (Σ := Σ) Γ
  (trans (if bit then P else arithmetic_code_apply (tSort sSProp)
    (checked_frame_negate _ _ _ _ certificate) P)) (trans Q) ->
 trans (if bit then yes else no) = Ast.tLambda arithmetic_proof_binder (trans Q)
  (Ast.tNat (mkInd key 0) (NatLit.of_N value)) ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (List.map trans [no;yes;map_no;map_yes;b;P]) 0 raw_body)
  (Ast.tNat (mkInd key 0) (NatLit.of_N value)).
Proof.
 intros boundary local arguments comparison sortedQ code_certificate handler_erased.
 destruct (arithmetic_worker_frame_selected_typed wfΣ certificate Γ P b bit
   map_yes map_no yes no raw_proof boundary local arguments comparison) as [selected].
 destruct selected as [argument [[[argument_typed erased] [domain_sorted handler_typed]] equation]].
 destruct (arithmetic_worker_codes_realize wfΣ hInj hHeads hNorm hComparison
   _ _ _ code_certificate _ _ domain_sorted sortedQ eq_refl eq_refl) as [codes].
 destruct (arithmetic_worker_continuation_retype Γ _ Q _ argument
   domain_sorted sortedQ codes handler_typed argument_typed) as [function_Q proof_Q].
 pose proof (arithmetic_proof_context Γ Q sortedQ) as extended.
 assert (body_typed : typing Σ (Γ ,, vass arithmetic_proof_binder sSProp Q)
   (tNat (mkInd key 0) (NatLit.of_N value)) (literal_nat_type key)).
 { now apply type_Nat with (view := view). }
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact equation|].
 pose proof (arithmetic_worker_handler_erased_beta Γ Q _ _ argument sortedQ
   body_typed function_Q proof_Q handler_erased) as reduced.
 cbn [Ast.subst] in reduced;exact reduced.
Qed.

(** The selected recursive handler is reduced by the same certified
    mechanism as a stopping handler. Its body is an arbitrary actually typed
    Nat computation; no numerical correctness is inferred from its shape. *)
Theorem arithmetic_worker_frame_checked_handler Γ boolean
 raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate (Σ := Σ) (key := key) (boolean := boolean)
  raw_negate raw_positive raw_negative raw_body)
 P b bit map_yes map_no yes no raw_proof Q body :
 arithmetic_frame_boundary_certificate raw_negate raw_positive raw_negative raw_body certificate bit raw_proof ->
 wf_local Σ Γ ->
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
  (arithmetic_boolean_frame_context key boolean
    (checked_frame_negate _ _ _ _ certificate) (checked_frame_positive _ _ _ _ certificate)
    (checked_frame_negative _ _ _ _ certificate)) ->
 convSpec0 typing Σ Γ b (arithmetic_boolean boolean bit) (literal_nat_type boolean) ->
 typing Σ Γ Q (tSort sSProp) ->
 arithmetic_worker_codes_certificate (Σ := Σ) Γ
  (trans (if bit then P else arithmetic_code_apply (tSort sSProp)
    (checked_frame_negate _ _ _ _ certificate) P)) (trans Q) ->
 typing Σ (Γ ,, vass arithmetic_proof_binder sSProp Q) body (literal_nat_type key) ->
 trans (if bit then yes else no) = Ast.tLambda arithmetic_proof_binder (trans Q) (trans body) ->
 ∥ ∑ argument,
  typing Σ Γ argument Q *
  (trans argument = Ast.subst (List.map trans [no;yes;map_no;map_yes;P]) 0 raw_proof) *
  arithmetic_worker_conversion Σ Γ key
   (Ast.subst (List.map trans [no;yes;map_no;map_yes;b;P]) 0 raw_body)
   (Ast.subst [trans argument] 0 (trans body)) ∥.
Proof.
 intros boundary local arguments comparison sortedQ code_certificate body_typed handler_erased.
 destruct (arithmetic_worker_frame_selected_typed wfΣ certificate Γ P b bit
  map_yes map_no yes no raw_proof boundary local arguments comparison)
  as [[argument [[[argument_typed erased] [domain_sorted handler_typed]] equation]]].
 destruct (arithmetic_worker_codes_realize wfΣ hInj hHeads hNorm hComparison
   _ _ _ code_certificate _ _ domain_sorted sortedQ eq_refl eq_refl) as [codes].
 destruct (arithmetic_worker_continuation_retype Γ _ Q _ argument
   domain_sorted sortedQ codes handler_typed argument_typed) as [function_Q proof_Q].
 apply sq;exists argument;split;[now split|].
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact equation|].
 exact (arithmetic_worker_handler_erased_beta Γ Q _ body argument sortedQ
   body_typed function_Q proof_Q handler_erased).
Qed.

End Handler.
