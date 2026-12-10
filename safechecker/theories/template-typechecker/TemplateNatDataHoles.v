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
From MetaRocq.SafeChecker Require Import TemplateNatCheckedHoles TemplateNatCheckedIslandAtom.
From MetaRocq.SafeChecker Require Import TemplateConversionVerdicts.

(** Candidate syntax is advisory.  The checked-hole library independently
    verifies atom correspondence, reconstruction and the surrounding body. *)
From MetaRocq.SafeChecker Require Import TemplateNatArithmeticIslands.
From MetaRocq.PCUIC Require Import PCUICWeakeningTyp.
(** Independently typed closed data values may be substituted only after
    checking the surrounding term under an exact local definition. The
    syntax hints below nominate data work; they never supply conversion. *)
Fixpoint data_hole_type_hint fuel raw :=
 match fuel with 0 => false | S fuel =>
 match raw with
 | Ast.tInd ind [] => existsb (fun name => eqb ind.(inductive_mind).2 name)
   ["[""Int""]@0"%bs; "[""List""]@1"%bs;
    "[""Lean"",""Omega"",""LinearCombo""]@0"%bs;
    "[""Lean"",""Omega"",""Coeffs""]@0"%bs;
    "[""Lean"",""Omega"",""IntList""]@0"%bs]
 | _ => existsb (data_hole_type_hint fuel) (islands_children raw)
 end end.
Definition data_hole_atom declarations universes valid_sort valid_instance guard
 (evaluate : Ast.Env.context -> Ast.term -> option Ast.term) context atom :=
 let infer := arithmetic_guarded_frame_infer declarations universes valid_sort valid_instance guard in
 let backend := template_completed_backend declarations universes in
 direct_bind (infer atom context) (fun A =>
 if data_hole_type_hint 12 A then
 direct_bind (direct_sort declarations universes context (infer A context)) (fun s =>
 if Sort.is_sprop s then p_ret None else
 direct_bind (direct_check declarations universes context (p_ret (Some A)) A) (fun _ =>
 p_ret (Some (A, s, islands_evaluate evaluate context atom))))
 else p_ret None).
Definition data_hole_step declarations universes valid_sort valid_instance guard evaluate
 target context raw atom body : partial (option Ast.term) :=
 if Ast.closedn 0 atom && eqb_template_term (Ast.subst [atom] 0 body) raw then
 direct_bind (data_hole_atom declarations universes valid_sort valid_instance guard evaluate context atom)
  (fun result => let '(A,s,cooked) := result in
   direct_bind (arithmetic_guarded_term_check declarations universes valid_sort valid_instance guard target
    (Ast.Env.vdef hole_name atom A :: context) body)
    (fun _ => p_ret (Some (Ast.subst [cooked] 0 body))))
 else p_ret None.

Fixpoint data_hole_fold declarations universes valid_sort valid_instance guard evaluate target context
 (atoms : list Ast.term) raw : partial Ast.term :=
 match atoms with [] => p_ret raw | atom :: rest =>
 let body := islands_make_body raw atom in
 if eqb_template_term body (Ast.lift 1 0 raw) then
  data_hole_fold declarations universes valid_sort valid_instance guard evaluate target context rest raw
 else p_bind (data_hole_step declarations universes valid_sort valid_instance guard evaluate target context raw atom body)
  (fun result => data_hole_fold declarations universes valid_sort valid_instance guard evaluate target context rest
   (match result with Some cooked => cooked | None => raw end)) end.
(** Avoid inferring unrelated closed proof and type applications. This hint
    only nominates data atoms; all successful replacements remain independently checked. *)
Definition data_hole_candidate_hint raw :=
 let '(function,args) := AstUtils.decompose_app raw in
 match raw with Ast.tProj _ _ => true | _ =>
 match function with Ast.tConst key _ =>
  String.prefix "[""Int"","""%bs key.2 ||
  String.prefix "[""List"","""%bs key.2 ||
  String.prefix "[""Lean"",""Omega"",""LinearCombo"","""%bs key.2 ||
  String.prefix "[""Lean"",""Omega"",""Coeffs"","""%bs key.2 ||
  String.prefix "[""Lean"",""Omega"",""IntList"","""%bs key.2 ||
  eqb key.2 "[""ISize"",""toInt""]@0"%bs || eqb key.2 "[""Int32"",""toInt""]@0"%bs ||
  existsb (fun arg => match arg with Ast.tInd ind [] =>
   eqb ind.(inductive_mind).2 "[""Int""]@0"%bs ||
   eqb ind.(inductive_mind).2 "[""Lean"",""Omega"",""LinearCombo""]@0"%bs
   | _ => false end) (firstn 3 args)
 | _ => false end end.
Fixpoint data_hole_candidates fuel seen todo result :=
 match fuel,todo with
 | 0,_ | _,[] => rev result
 | S fuel, raw :: rest =>
  if existsb (eqb_template_term raw) seen then data_hole_candidates fuel seen rest result else
  let result := match raw with Ast.tApp _ _ | Ast.tProj _ _ =>
    if Ast.closedn 0 raw && data_hole_candidate_hint raw then raw :: result else result | _ => result end in
  data_hole_candidates fuel (raw::seen) (islands_children raw ++ rest) result
 end.
Local Abbreviation data_hole_candidate_budget := (Init.Nat.of_num_uint 8192%uint).
Local Abbreviation data_hole_fold_budget := (Init.Nat.of_num_uint 512%uint).

Fixpoint data_hole_normalize rounds declarations universes valid_sort valid_instance guard evaluate target context raw :=
 match rounds with 0 => p_ret raw | S rounds =>
 p_bind (data_hole_fold declarations universes valid_sort valid_instance guard evaluate target context
  (firstn data_hole_fold_budget (data_hole_candidates data_hole_candidate_budget [] [raw] [])) raw)
  (data_hole_normalize rounds declarations universes valid_sort valid_instance guard evaluate target context)
 end.

Definition data_hole_compare declarations universes
 (compare : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool))
 valid_sort valid_instance guard (validate : Ast.Env.context -> partial (option unit))
 (fuel : nat) nat target context lhs rhs : partial (option bool) :=
 match template_nat_literal_type declarations nat,
   template_boolean_literal_type declarations (oracle_boolean nat) with
 | Some _, Some _ => direct_bind (validate context) (fun _ =>
   let infer := arithmetic_guarded_frame_infer declarations universes valid_sort valid_instance guard in
   direct_bind (@direct_sort declarations universes (template_completed_backend declarations universes)
     context (infer (Ast.tInd target []) context)) (fun sort =>
   if Sort.is_sprop sort then p_ret None else
   direct_bind (arithmetic_guarded_term_check declarations universes valid_sort valid_instance guard target context lhs) (fun _ =>
   direct_bind (arithmetic_guarded_term_check declarations universes valid_sort valid_instance guard target context rhs) (fun _ =>
   p_bind (oracle_registration_share valid_sort valid_instance declarations universes nat (oracle_boolean nat)
     (oracle_registration declarations universes valid_sort valid_instance nat (oracle_boolean nat))) (fun flags =>
   let evaluate := fun context term => oracle_rule_scope nat flags
      (fun _ => islands_residual_eval declarations universes nat flags fuel context term) in
   p_bind (data_hole_normalize 4 declarations universes valid_sort valid_instance guard evaluate target context
     (islands_evaluate evaluate context lhs)) (fun data_left =>
   p_bind (data_hole_normalize 4 declarations universes valid_sort valid_instance guard evaluate target context
     (islands_evaluate evaluate context rhs)) (fun data_right =>
   let guesses := islands_number_guesses data_left data_right in
   p_bind (islands_normalize declarations universes valid_sort valid_instance guard nat target context guesses data_left) (fun left =>
   p_bind (islands_normalize declarations universes valid_sort valid_instance guard nat target context guesses data_right) (fun right =>
   p_bind (compare context left right)
   (fun answer => p_ret (match answer with Some true => Some true | _ => None end)))))))))))
 | _,_ => p_ret None end.



Fixpoint data_hole_find {X Y} (f : X -> option Y) (xs : list X) : option Y :=
 match xs with [] => None | x::xs => match f x with Some y => Some y | None => data_hole_find f xs end end.
Definition data_hole_signed_nat (context : Ast.Env.context) : option inductive :=
 data_hole_find (fun declaration => match fst (AstUtils.decompose_app declaration.(TemplateBasicAst.decl_type)) with
 | Ast.tInd ind [] => if eqb ind.(inductive_mind).2 "[""Int32""]@0"%bs ||
                        eqb ind.(inductive_mind).2 "[""ISize""]@0"%bs
   then Some (mkInd (fst ind.(inductive_mind),"[""Nat""]@0"%bs) 0) else None
 | _ => None end) context.
Fixpoint data_hole_try declarations universes compare valid_sort valid_instance guard validate fuel nat
 (targets : list inductive) context left right : partial (option bool) :=
 match targets with [] => p_ret None | target :: rest =>
 p_bind (data_hole_compare declarations universes compare valid_sort valid_instance guard validate fuel nat target context left right)
 (fun answer => match answer with Some true => p_ret (Some true) | _ =>
  data_hole_try declarations universes compare valid_sort valid_instance guard validate fuel nat rest context left right end)
 end.
Definition data_hole_frontend declarations universes compare valid_sort valid_instance guard validate fuel
 context left right : partial (option bool) :=
 match data_hole_signed_nat context with None => p_ret None | Some nat =>
 if eqb_template_term left right then p_ret None else
 data_hole_try declarations universes compare valid_sort valid_instance guard validate fuel nat
  [mkInd (fst nat.(inductive_mind),"[""Int""]@0"%bs) 0; oracle_boolean nat] context left right end.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Context (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
 (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).

Definition data_atom_agrees Γ raw (result : Ast.term * Sort.t * Ast.term) :=
 let '(A,s,cooked) := result in
 ∥ ∑ T left right,
  (Σ ⨾ Γ ⊢ T : tSort s) * (Sort.is_sprop s = false) *
  (Σ ⨾ Γ ⊢ left : T) * (Σ ⨾ Γ ⊢ right : T) *
  (Σ ⨾ Γ ⊢ left ≡ right : T) *
  (trans T = A) * (trans left = raw) * (trans right = cooked) ∥.
Lemma data_hole_atom_correct evaluate Γ raw :
 eval_sound (Σ := Σ) evaluate -> wf_local Σ Γ ->
 exists result, data_hole_atom declarations (template_universes Σ) valid_sort valid_instance guard
  evaluate (trans_local Γ) raw ↦ result /\
 match result with None => True | Some answer => data_atom_agrees Γ raw answer end.
Proof.
 intros sound local. unfold data_hole_atom.
 pose proof (environment := completed_direct_environment_contract wfΣ declarations translated).
 pose proof (comparison := completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated).
 pose proof (inferred := arithmetic_guarded_frame_infer_correct wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances guard guard_valid Γ raw local).
 destruct inferred as [[A|] [run accepted]].
 2: { exists None. split; [now apply direct_bind_none|exact I]. }
 destruct (data_hole_type_hint 12 A) eqn:hint.
 2: { exists None. split; [eapply direct_bind_some; [exact run|rewrite hint; apply hasdef_ret]|exact I]. }
 pose proof (inferred_type := arithmetic_guarded_frame_infer_correct wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances guard guard_valid Γ A local).
 destruct (direct_sort_correct wfΣ hInj hNorm hComparison environment comparison Γ A _ inferred_type)
  as [[s|] [sort_run sorted]].
 2: { exists None. split; [eapply direct_bind_some; [exact run|rewrite hint; now apply direct_bind_none]|exact I]. }
 destruct (Sort.is_sprop s) eqn:proof_sort.
 - exists None. split; [eapply direct_bind_some; [exact run|rewrite hint; eapply direct_bind_some; [exact sort_run|rewrite proof_sort; apply hasdef_ret]]|exact I].
 - destruct sorted as [[T [typed_type erased_type]]].
   assert (inference : direct_inference_correct (Σ := Σ) Γ raw (p_ret (Some A))).
   { exists (Some A). split; [apply hasdef_ret|exact accepted]. }
   pose proof (checked := direct_check_correct wfΣ hInj hNorm hComparison environment comparison
    Γ raw _ T s typed_type inference).
   rewrite erased_type in checked.
   destruct checked as [[ok|] [check_run typed]].
   2: { exists None. split.
     - eapply direct_bind_some; [exact run|]. rewrite hint. eapply direct_bind_some; [exact sort_run|rewrite proof_sort; now apply direct_bind_none].
     - exact I. }
   destruct typed as [[source [source_type source_erased]]].
   destruct (islands_evaluate_correct wfΣ evaluate Γ source T s raw sound source_type typed_type proof_sort source_erased)
    as [[destination [[destination_type conversion] destination_erased]]].
   exists (Some (A,s,trans destination)). split.
   + eapply direct_bind_some; [exact run|]. rewrite hint. eapply direct_bind_some; [exact sort_run|]. rewrite proof_sort.
     eapply direct_bind_some; [exact check_run|]. rewrite destination_erased. apply hasdef_ret.
   + unfold data_atom_agrees. apply sq. exists T,source,destination. repeat split; assumption.
Qed.

Lemma data_hole_step_correct evaluate Γ T sort target raw atom body :
 eval_sound (Σ := Σ) evaluate -> wf_local Σ Γ ->
 Σ ⨾ Γ ⊢ T : tSort sort -> trans T = Ast.tInd target [] ->
 exists result, data_hole_step declarations (template_universes Σ) valid_sort valid_instance guard
  evaluate target (trans_local Γ) raw atom body ↦ result /\
 match result with None => True | Some cooked =>
 ∥ ∑ left right, (Σ ⨾ Γ ⊢ left : T) * (Σ ⨾ Γ ⊢ right : T) *
  (Σ ⨾ Γ ⊢ left ≡ right : T) * (trans left = raw) * (trans right = cooked) ∥ end.
Proof.
 intros sound local sorted_target erased_target. unfold data_hole_step.
 destruct (Ast.closedn 0 atom && eqb_template_term (Ast.subst [atom] 0 body) raw) eqn:eligible.
 2: { exists None. split; [apply hasdef_ret|exact I]. }
 apply Bool.andb_true_iff in eligible as [closed reconstructed].
 destruct (eqb_template_term_spec (Ast.subst [atom] 0 body) raw) as [same|different];
  [clear reconstructed; rename same into reconstructed|discriminate].
 destruct (data_hole_atom_correct evaluate Γ atom sound local) as [[[[A sa] cooked]|] [atom_run agrees]].
 2: { exists None. split; [now apply direct_bind_none|exact I]. }
 destruct agrees as [[sourceA [x [y [[[[[[[sorted relevant] tx] ty] conversion] erasedA] erasedx] erasedy]]]]].
 assert (relevance : relevance_of_sort sa = Relevant).
 { destruct sa; cbn in relevant |- *; try reflexivity; discriminate. }
 assert (extended : wf_local Σ (Γ ,, vdef hole_name sa x sourceA)).
 { apply (All_local_env_snoc local). cbn.
   exact (tx, (sa; (sorted, box (conj eq_refl relevance)))). }
 pose proof (weakened := weakening (gcc := gcc) Σ Γ [vdef hole_name sa x sourceA]
   T (tSort sort) wfΣ extended sorted_target).
 change (Σ ⨾ Γ ,, vdef hole_name sa x sourceA ⊢ lift0 1 T : tSort sort) in weakened.
 assert (erased_weakened : trans (lift0 1 T) = Ast.tInd target []).
 { rewrite trans_lift, erased_target. reflexivity. }
 pose proof (checked := islands_guarded_check_correct wfΣ hInj hHeads hNorm hComparison
   declarations translated valid_sort valid_instance sorts instances guard guard_valid
   (Γ ,, vdef hole_name sa x sourceA) (lift0 1 T) sort target body extended weakened erased_weakened).
 assert (erased_extended : trans_local (Γ ,, vdef hole_name sa x sourceA) =
   Ast.Env.vdef hole_name atom A :: trans_local Γ).
 { change (Ast.Env.vdef hole_name (trans x) (trans sourceA) :: trans_local Γ = Ast.Env.vdef hole_name atom A :: trans_local Γ).
   now rewrite erasedx,erasedA. }
 rewrite erased_extended in checked.
 destruct checked as [[ok|] [body_run body_typed]].
 2: { exists None. split; [eapply direct_bind_some; [exact atom_run|now apply direct_bind_none]|exact I]. }
 destruct body_typed as [[source_body [typed_body erased_body]]].
 assert (converted : Σ ⨾ Γ ⊢ source_body {0:=x} ≡ source_body {0:=y} : T).
 { eapply (checked_let_hole_at wfΣ Γ hole_name sa sourceA source_body T x y); eauto. }
 destruct (conv_typing wfΣ _ _ _ _ converted) as [left_typed right_typed].
 exists (Some (Ast.subst [cooked] 0 body)). split.
 - eapply direct_bind_some; [exact atom_run|]. eapply direct_bind_some; [exact body_run|apply hasdef_ret].
 - apply sq. exists (source_body {0:=x}), (source_body {0:=y}). repeat split; try assumption.
   + change (trans (subst [x] 0 source_body) = raw).
     rewrite (TemplateConversionTranslation.trans_subst source_body [x] 0).
     cbn [map]. now rewrite erased_body,erasedx.
   + change (trans (subst [y] 0 source_body) = Ast.subst [cooked] 0 body).
     rewrite (TemplateConversionTranslation.trans_subst source_body [y] 0).
     cbn [map]. now rewrite erased_body,erasedy.
Qed.

Lemma data_hole_fold_correct evaluate Γ T sort target atoms raw source :
 eval_sound (Σ := Σ) evaluate -> wf_local Σ Γ ->
 Σ ⨾ Γ ⊢ T : tSort sort -> trans T = Ast.tInd target [] ->
 Σ ⨾ Γ ⊢ source : T -> trans source = raw ->
 exists result, data_hole_fold declarations (template_universes Σ) valid_sort valid_instance guard
  evaluate target (trans_local Γ) atoms raw ↦ result /\
 ∥ ∑ destination, (Σ ⨾ Γ ⊢ destination : T) * (Σ ⨾ Γ ⊢ source ≡ destination : T) * (trans destination = result) ∥.
Proof.
 intros sound local sorted erased. induction atoms as [|atom rest IH] in raw,source |- *; intros typed erased_source.
 - exists raw. split; [apply hasdef_ret|]. apply sq. exists source. repeat split; try assumption. now apply conv_Refl.
 - cbn [data_hole_fold]. destruct (eqb_template_term (islands_make_body raw atom) (Ast.lift 1 0 raw));
    [now apply IH|].
   destruct (data_hole_step_correct evaluate Γ T sort target raw atom (islands_make_body raw atom)
    sound local sorted erased) as [[cooked|] [step_run step_sound]].
   + destruct step_sound as [[left [right [[[[typed_left typed_right] converted] erased_left] erased_right]]]].
     destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
        (eq_trans erased_source (eq_sym erased_left)) typed typed_left (PCUICConversionChain.chain_nil _ _ _)) as [coherent].
     destruct (IH cooked right typed_right erased_right) as [result [fold_run [[destination [[destination_type tail] erased_destination]]]]].
     exists result. split; [eapply hasdef_bind; eassumption|].
     apply sq. exists destination. repeat split; try assumption.
     eapply conv_Trans; [exact (typing_closed_context typed)|exact coherent|].
     eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted|exact tail].
   + destruct (IH raw source typed erased_source) as [result [fold_run agrees]].
     exists result. split; [eapply hasdef_bind; eassumption|exact agrees].
Qed.
Lemma data_hole_normalize_correct rounds evaluate Γ T sort target raw source :
 eval_sound (Σ := Σ) evaluate -> wf_local Σ Γ ->
 Σ ⨾ Γ ⊢ T : tSort sort -> trans T = Ast.tInd target [] ->
 Σ ⨾ Γ ⊢ source : T -> trans source = raw ->
 exists result, data_hole_normalize rounds declarations (template_universes Σ) valid_sort valid_instance guard
  evaluate target (trans_local Γ) raw ↦ result /\
 ∥ ∑ destination, (Σ ⨾ Γ ⊢ destination : T) * (Σ ⨾ Γ ⊢ source ≡ destination : T) * (trans destination = result) ∥.
Proof.
 intros sound local sorted erased. induction rounds as [|rounds IH] in raw,source |- *; intros typed erased_source.
 - exists raw. split; [apply hasdef_ret|]. apply sq. exists source. repeat split; try assumption. now apply conv_Refl.
 - cbn [data_hole_normalize].
   destruct (data_hole_fold_correct evaluate Γ T sort target (firstn data_hole_fold_budget (data_hole_candidates data_hole_candidate_budget [] [raw] [])) raw source sound local sorted erased typed erased_source)
    as [cooked [fold_run [[middle [[middle_type converted] erased_middle]]]]].
   destruct (IH cooked middle middle_type erased_middle) as [result [tail_run [[destination [[destination_type tail] erased_destination]]]]].
   exists result. split; [eapply hasdef_bind; eassumption|].
   apply sq. exists destination. repeat split; try assumption.
   eapply conv_Trans; [exact (typing_closed_context typed)|exact converted|exact tail].
Qed.
Context (compare : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool))
 (compare_correct : forall Γ left right T sort,
  Σ ⨾ Γ ⊢ left : T -> Σ ⨾ Γ ⊢ right : T -> Σ ⨾ Γ ⊢ T : tSort sort ->
  exists answer, compare (trans_local Γ) (trans left) (trans right) ↦ answer /\
   (answer = Some true -> ∥ Σ ⨾ Γ ⊢ left ≡ right : T ∥))
 (validate : Ast.Env.context -> partial (option unit))
 (validated : forall raw, validate raw ↦ Some tt -> ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥)
 (validate_total : forall raw, exists result, validate raw ↦ result).
Lemma data_hole_compare_correct fuel nat target context lhs rhs :
 exists result, data_hole_compare declarations (template_universes Σ) compare
   valid_sort valid_instance guard validate fuel nat target context lhs rhs ↦ result /\
   islands_agreement Σ context lhs rhs result.
Proof.
 unfold data_hole_compare.
 destruct (template_nat_literal_type declarations nat) as [nat_type|] eqn:nat_checked;
  [|exists None; split; [apply hasdef_ret|discriminate]].
 destruct (template_boolean_literal_type declarations (oracle_boolean nat)) as [bool_type|] eqn:bool_checked;
  [|exists None; split; [apply hasdef_ret|discriminate]].
 destruct (validate_total context) as [[[]|] computed].
 2: { exists None. split; [now apply direct_bind_none|discriminate]. }
 eapply islands_direct_bind_correct; [exact computed|].
 destruct (validated context computed) as [[Γ [local erased_context]]]. subst context.
 cbn zeta.
 pose proof (environment := completed_direct_environment_contract wfΣ declarations translated).
 pose proof (comparison := completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated).
 pose proof (inferred := arithmetic_guarded_frame_infer_correct wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances guard guard_valid Γ (Ast.tInd target []) local).
 destruct (direct_sort_correct wfΣ hInj hNorm hComparison environment comparison Γ _ _ inferred)
   as [[sort|] [sorted_run sorted_correct]].
 2: { exists None. split; [now apply direct_bind_none|discriminate]. }
 eapply islands_direct_bind_correct; [exact sorted_run|].
 destruct (Sort.is_sprop sort) eqn:relevant.
 { exists None. split; [apply hasdef_ret|discriminate]. }
 destruct sorted_correct as [[T [sorted erased_T]]].
 destruct (islands_guarded_check_correct wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances guard guard_valid Γ T sort target lhs local sorted erased_T)
   as [[[]|] [left_checked left_correct]].
 2: { exists None. split; [now apply direct_bind_none|discriminate]. }
 eapply islands_direct_bind_correct; [exact left_checked|].
 destruct (islands_guarded_check_correct wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances guard guard_valid Γ T sort target rhs local sorted erased_T)
   as [[[]|] [right_checked right_correct]].
 2: { exists None. split; [now apply direct_bind_none|discriminate]. }
 eapply islands_direct_bind_correct; [exact right_checked|].
 destruct left_correct as [[left [typed_left erased_left]]].
 destruct right_correct as [[right [typed_right erased_right]]].
 destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations Γ nat (NatLit.of_N 0) nat_type
   translated local nat_checked) as [[typed_native _]].
 destruct (literal_typed_metadata Σ Γ (tNat nat (NatLit.of_N 0)) (tInd nat [] []) typed_native)
   as [md [[view found] member]].
 destruct nat as [key index]; cbn in member; subst index.
 destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
 destruct (oracle_registration_total wfΣ hInj hHeads hNorm hComparison translated view found
   bview bfound valid_sort valid_instance sorts instances) as [flags registered].
 unfold oracle_registration_share. eapply islands_bind_correct; [exact registered|].
 pose proof (ops_sound := oracle_registration_sound wfΣ hInj hHeads hNorm hComparison translated view found
   bview bfound valid_sort valid_instance sorts instances flags registered).
 pose proof (sound := evaluator_sound wfΣ hInj hHeads hNorm translated (oracle_keep (mkInd key 0) flags) _
   (nat_rule_sound wfΣ hInj hHeads hNorm hComparison view found bview bfound _ fuel ops_sound) fuel).
 cbn zeta. unfold oracle_rule_scope.
 destruct (islands_evaluate_correct wfΣ _ Γ left T sort lhs sound typed_left sorted relevant erased_left)
   as [[left0 [[typed_left0 converted_left0] erased_left0]]].
 destruct (islands_evaluate_correct wfΣ _ Γ right T sort rhs sound typed_right sorted relevant erased_right)
   as [[right0 [[typed_right0 converted_right0] erased_right0]]].
 destruct (data_hole_normalize_correct 4 _ Γ T sort target _ left0 sound local sorted erased_T typed_left0 erased_left0)
  as [data_left [data_left_run [[left_data [[typed_left_data converted_left_data] erased_left_data]]]]].
 eapply islands_bind_correct; [exact data_left_run|].
 destruct (data_hole_normalize_correct 4 _ Γ T sort target _ right0 sound local sorted erased_T typed_right0 erased_right0)
  as [data_right [data_right_run [[right_data [[typed_right_data converted_right_data] erased_right_data]]]]].
 eapply islands_bind_correct; [exact data_right_run|].
 pose (guesses := islands_number_guesses (trans left_data) (trans right_data)).
 destruct (islands_normalize_correct wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances guard guard_valid key Γ T sort target guesses _ left_data
  local sorted erased_T typed_left_data erased_left_data)
  as [normalized_left [left_run [[left1 [[typed_left1 converted_left1] erased_left1]]]]].
 unfold guesses in left_run. rewrite erased_left_data,erased_right_data in left_run.
 eapply islands_bind_correct; [exact left_run|].
 destruct (islands_normalize_correct wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances guard guard_valid key Γ T sort target guesses _ right_data
  local sorted erased_T typed_right_data erased_right_data)
  as [normalized_right [right_run [[right1 [[typed_right1 converted_right1] erased_right1]]]]].
 unfold guesses in right_run. rewrite erased_left_data,erased_right_data in right_run.
 eapply islands_bind_correct; [exact right_run|].
 destruct (compare_correct Γ left1 right1 T sort typed_left1 typed_right1 sorted) as [answer [compared agreement]].
 rewrite erased_left1,erased_right1 in compared.
 eapply islands_bind_correct; [exact compared|].
 exists (match answer with Some true => Some true | _ => None end). split.
 - destruct answer as [[]|]; apply hasdef_ret.
 - intro accepted. destruct answer as [[]|]; try discriminate.
   destruct (agreement eq_refl) as [joined]. apply sq.
   exists Γ,left,right,T,sort. repeat split; try assumption; try reflexivity.
   eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted_left0|].
   eapply conv_Trans; [exact (typing_closed_context typed_left0)|exact converted_left_data|].
   eapply conv_Trans; [exact (typing_closed_context typed_left_data)|exact converted_left1|].
   eapply conv_Trans; [exact (typing_closed_context typed_left1)|exact joined|].
   apply conv_Sym. eapply conv_Trans; [exact (typing_closed_context typed_right)|exact converted_right0|].
   eapply conv_Trans; [exact (typing_closed_context typed_right0)|exact converted_right_data|exact converted_right1].
Qed.


Lemma data_hole_try_correct fuel nat targets context left right :
 exists answer, data_hole_try declarations (template_universes Σ) compare valid_sort valid_instance guard validate
  fuel nat targets context left right ↦ answer /\ islands_agreement Σ context left right answer.
Proof.
 induction targets as [|target rest IH]; cbn [data_hole_try].
 - exists None. split; [apply hasdef_ret|discriminate].
 - destruct (data_hole_compare_correct fuel nat target context left right) as [answer [run correct]].
   destruct answer as [[|]|].
   + exists (Some true). split; [eapply hasdef_bind; [exact run|apply hasdef_ret]|exact correct].
   + destruct IH as [out [tail agrees]]. exists out. split; [eapply hasdef_bind; eassumption|exact agrees].
   + destruct IH as [out [tail agrees]]. exists out. split; [eapply hasdef_bind; eassumption|exact agrees].
Qed.
Lemma data_hole_frontend_correct fuel context left right :
 exists answer, data_hole_frontend declarations (template_universes Σ) compare valid_sort valid_instance guard validate
  fuel context left right ↦ answer /\ islands_agreement Σ context left right answer.
Proof.
 unfold data_hole_frontend. destruct (data_hole_signed_nat context) as [nat|].
 2: { exists None. split; [apply hasdef_ret|discriminate]. }
 destruct (eqb_template_term left right).
 - exists None. split; [apply hasdef_ret|discriminate].
 - apply data_hole_try_correct.
Qed.
End Correctness.
