(* Distributed under the terms of the MIT license. *)
(** Closed local data may hide an otherwise literal Boolean computation.
    Expansion is only candidate discovery: the original term is independently
    typed and compared to the candidate by the completed, non-arithmetic
    backend. No local proof body is reduced and no conversion verdict cached. *)
From MetaRocq.SafeChecker Require Import TemplateNatBooleanHeadProposal
 TemplateNatCheckedNumeral TemplateNatBooleanEvaluator TemplateNatWorkerBooleanEvaluator
 TemplateDirectConversionModel TemplateNatBooleanFrameValidation.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.Utils Require Import utils CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICCumulativitySpec PCUICNatLiteralShape PCUICNatBoolean PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICLiftSubst PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionSplitTotality
 TemplateDirectCheck TemplateNatArithmeticBackend TemplateNatArithmeticBackendProofs
 TemplateNatBooleanHead TemplateCertifiedStrategy TemplateNatArithmeticValidation
 TemplateConversionSplitNeutrals TemplateConversionHeadRanks PCUICSafeConversionView.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.

From MetaRocq.PCUIC Require Import PCUICWeakeningTyp.
From MetaRocq.SafeChecker Require Import TemplateNatLocalBooleanHeadProposal.

(** Discovery is deliberately untrusted. Only closed Relevant definitions are
    observed, tail first; all resulting terms are checked independently. *)
Definition arithmetic_closed_substitution (values : list (option Ast.term)) :=
 mapi (fun n value => match value with Some body => body | None => Ast.tRel n end) values.
Fixpoint arithmetic_closed_definitions (context : list (TemplateBasicAst.context_decl Ast.term)) : list (option Ast.term) :=
 match context with
 | [] => []
 | d::tail =>
   let values := arithmetic_closed_definitions tail in
   let value := match d.(TemplateBasicAst.decl_name).(binder_relevance),
                      d.(TemplateBasicAst.decl_body) with
    | Relevant,Some body =>
      let candidate := shared_subst0 (arithmetic_closed_substitution values) body in
      if Ast.closedn 0 candidate then Some candidate else None
    | _,_ => None end in
   value::values
 end.
Definition arithmetic_closed_candidate context raw :=
 shared_subst0 (arithmetic_closed_substitution (arithmetic_closed_definitions context)) raw.
Fixpoint arithmetic_certificate_return raw :=
 match raw with
 | Ast.tProd _ _ body | Ast.tCast body _ _ => arithmetic_certificate_return body
 | Ast.tInd ind [] => String.prefix "[""Bool""]@" ind.(inductive_mind).2
 | _ => false end.
Definition arithmetic_certificate_surface declarations raw :=
 match fst (AstUtils.decompose_app raw) with
 | Ast.tConst key _ => match template_lookup declarations key with
   | Some (Ast.Env.ConstantDecl c) => arithmetic_certificate_return c.(Ast.Env.cst_type)
   | _ => false end
 | _ => false end.
Definition arithmetic_certificate_request declarations q :=
 match q with
 | split_local (request_whnf context raw) =>
   if arithmetic_local_boolean_surface raw ||
      negb (arithmetic_certificate_surface declarations raw) then false else
   if Ast.closedn 0 raw then false else
   let candidate := arithmetic_closed_candidate context raw in
   Ast.closedn 0 candidate && negb (eqb_template_term raw candidate)
 | _ => false end.

Definition arithmetic_frozen_boolean declarations universes
 (frozen : template_split_driver declarations universes) boolean candidate :=
 let check bit := frozen.(template_split_execute)
   (split_compare [] (Ast.tInd (mkInd boolean 0) []) Sort.type1 []
     (Ast.tInd (mkInd boolean 0) []) Sort.type1 candidate (arithmetic_raw_boolean (mkInd boolean 0) bit)) in
 p_bind (check true) (fun answer => match answer with
 | Some true => p_ret (Some true)
 | _ => p_bind (check false) (fun answer => match answer with
   | Some true => p_ret (Some false) | _ => p_ret None end)
 end).

(** The frozen backend precedes this proposal. Its result must certify the
    closed candidate as true; candidate discovery itself authorizes nothing. *)
Definition arithmetic_closed_certificate declarations universes valid_sort valid_instance
 (frozen : template_split_driver declarations universes)
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_local (request_whnf context raw) =>
   if arithmetic_certificate_request declarations q then
    let candidate := arithmetic_closed_candidate context raw in
    if negb (Ast.closedn 0 candidate) || eqb_template_term raw candidate then p_ret None else
    match arithmetic_head_boolean_family declarations declarations with
    | None => p_ret None
    | Some boolean =>
     let ind := mkInd boolean 0 in
     direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context) (fun _ =>
     direct_bind (arithmetic_numeral_term_check declarations universes valid_sort valid_instance ind context raw) (fun _ =>
     direct_bind (arithmetic_numeral_term_check declarations universes valid_sort valid_instance ind [] candidate) (fun _ =>
     p_bind (@infer_template_backend_conversion declarations universes
       (template_completed_backend declarations universes) context raw candidate) (fun same =>
       match same with
       | Some true => direct_bind (arithmetic_frozen_boolean declarations universes frozen boolean candidate)
          (fun bit => p_ret (Some (Some (arithmetic_raw_boolean (mkInd boolean 0) bit))))
       | _ => p_ret None end))))
    end
   else p_ret None
 | _ => p_ret None
 end.

Section Refinement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext}
 (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ} (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 (frozen : template_split_backend declarations (template_universes Σ))
 (body_agrees : frozen.(template_split_body) =
   (template_completed_backend declarations (template_universes Σ)).(template_split_body)).

Lemma arithmetic_frozen_values {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
  frozen.(template_split_execute)
   (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s (trans t) (trans u))
    ↦ Some answer /\
  (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
 pose (problem := {| problem_context := Γ;problem_left := t;problem_right := u;
  problem_type := A;problem_sort := s;problem_kind := CompareValue;
  problem_left_typed := left;problem_right_typed := right;problem_type_sorted := sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
   (origin_own_request problem) eq_refl) as [answer [computed agrees]].
 exists answer;split;[|exact agrees].
 apply template_split_graph_execute. rewrite body_agrees. exact computed.
Qed.

Lemma arithmetic_frozen_boolean_correct boolean bmd
 (view : literal_block_view LiteralBool boolean bmd)
 (found : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) source
 (typed : typing Σ [] source (literal_nat_type boolean)) :
 exists result, arithmetic_frozen_boolean declarations (template_universes Σ) frozen boolean (trans source) ↦ result /\
 match result with None => True | Some bit =>
   ∥ convSpec0 typing Σ [] source (arithmetic_boolean boolean bit) (literal_nat_type boolean) ∥ end.
Proof.
 destruct (arithmetic_frozen_values (sq typed)
   (sq (arithmetic_boolean_typing view found [] true ltac:(constructor)))
   (sq (arithmetic_boolean_type_typing view found [] ltac:(constructor)))) as [a [first agrees]].
 rewrite arithmetic_boolean_erasure in first.
 unfold arithmetic_frozen_boolean.
 destruct a.
 - exists (Some true);split;[eapply hasdef_bind;[exact first|apply hasdef_ret]|now apply agrees].
 - destruct (arithmetic_frozen_values (sq typed)
     (sq (arithmetic_boolean_typing view found [] false ltac:(constructor)))
     (sq (arithmetic_boolean_type_typing view found [] ltac:(constructor)))) as [b [second agrees']].
   rewrite arithmetic_boolean_erasure in second.
   destruct b;[exists (Some false)|exists None];split.
   + eapply hasdef_bind;[exact first|]. cbn;eapply hasdef_bind;[exact second|apply hasdef_ret].
   + now apply agrees'.
   + eapply hasdef_bind;[exact first|]. cbn;eapply hasdef_bind;[exact second|apply hasdef_ret].
   + exact I.
Qed.

Lemma arithmetic_closed_boolean_value boolean bmd
 (view : literal_block_view LiteralBool boolean bmd)
 (found : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) candidate bit :
 arithmetic_numeral_term_check declarations (template_universes Σ) valid_sort valid_instance
   (mkInd boolean 0) [] candidate ↦ Some tt ->
 arithmetic_frozen_boolean declarations (template_universes Σ) frozen boolean candidate ↦ Some bit ->
 forall Γ, wf_local Σ Γ ->
 ∥ ∑ source, ((typing Σ Γ source (literal_nat_type boolean)) * (trans source = candidate)) *
   convSpec0 typing Σ Γ source (arithmetic_boolean boolean bit) (literal_nat_type boolean) ∥.
Proof.
 intros checked compared Γ local.
 destruct (arithmetic_local_boolean_check_correct wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances boolean bmd view found [] candidate ltac:(constructor))
  as [answer [ran sound]].
 pose proof (direct_hasdef_unique _ _ _ ran checked) as same. subst answer.
 destruct sound as [[source [typed erased]]].
 destruct (arithmetic_frozen_boolean_correct boolean bmd view found source typed) as [result [evaluated correct]].
 rewrite erased in evaluated.
 pose proof (direct_hasdef_unique _ _ _ evaluated compared) as same;subst result.
 destruct correct as [converted].
 pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
 assert (extended : wf_local Σ ([] ,,, Γ)) by (now rewrite app_context_nil_l).
 pose proof (weakening (gcc := gcc) Σ [] Γ source (literal_nat_type boolean) wfΣ extended typed) as typed'.
 rewrite app_context_nil_l, (lift_closed _ 0 source closed) in typed'.
 cbn [literal_nat_type lift0 lift] in typed'.
 pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := []) (Γ' := []) (Γ'' := Γ)
   extended eq_refl converted) as converted'.
 rewrite !app_context_nil_l in converted';cbn [app_context] in converted'.
 rewrite (lift_closed _ 0 source closed) in converted'.
 cbn [literal_nat_type arithmetic_boolean lift0 lift map] in converted'.
 apply sq;exists source;exact ((typed',erased),converted').
Qed.

Lemma arithmetic_closed_certificate_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_closed_certificate declarations (template_universes Σ)
    valid_sort valid_instance frozen).
Proof.
 intros q result observed. destruct q as [request| | ];
  cbn [arithmetic_closed_certificate] in observed;
  try (apply arithmetic_validation_return_inv in observed;discriminate).
 destruct request;cbn [arithmetic_closed_certificate] in observed;
  try (apply arithmetic_validation_return_inv in observed;discriminate).
 destruct arithmetic_certificate_request;[|apply arithmetic_validation_return_inv in observed;discriminate].
 set (candidate := arithmetic_closed_candidate Γ t) in *.
 destruct (negb (Ast.closedn 0 candidate) || eqb_template_term t candidate);
  [apply arithmetic_validation_return_inv in observed;discriminate|].
 destruct (arithmetic_head_boolean_family declarations declarations) as [boolean|] eqn:family;
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[unit|] [context_checked rest]];
  [destruct unit|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[unit|] [original_checked rest2]];
  [destruct unit|apply arithmetic_validation_return_inv in rest2;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[unit|] [candidate_checked rest3]];
  [destruct unit|apply arithmetic_validation_return_inv in rest3;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest3) as [[[]|] [between rest4]];
  try (apply arithmetic_validation_return_inv in rest4;discriminate).
 destruct (arithmetic_validation_bind_inv _ _ _ rest4) as [[bit|] [evaluated returned]];
  try (apply arithmetic_validation_return_inv in returned;discriminate).
 apply arithmetic_validation_return_inv in returned;injection returned as <-.
 destruct (arithmetic_head_boolean_family_checked _ _ _ family) as [A checked].
 destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
 destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances Γ context_checked) as [[context [local erased_context]]].
 destruct (arithmetic_closed_boolean_value boolean bmd bview bfound candidate bit candidate_checked evaluated context local)
  as [[source [[typed erased] converted]]].
 destruct (arithmetic_local_boolean_check_correct wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances boolean bmd bview bfound context t local)
  as [accepted [ran sound]].
 rewrite erased_context in ran.
 pose proof (direct_hasdef_unique _ _ _ ran original_checked) as same;subst accepted.
 destruct sound as [[original [original_typed original_erased]]].
 rewrite <- erased_context, <- original_erased, <- erased in between.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (bridge : ∥ convSpec0 typing Σ context original source (literal_nat_type boolean) ∥).
 { eapply (proj1 (direct_model_conversion_iff comparison (sq original_typed) (sq typed)
   (sq (arithmetic_boolean_type_typing bview bfound context local))));exact between. }
 destruct bridge as [bridge].
 assert (to_bit : convSpec0 typing Σ context original (arithmetic_boolean boolean bit) (literal_nat_type boolean)).
 { eapply conv_Trans;[exact (typing_closed_context original_typed)|exact bridge|exact converted]. }
 destruct (boolean_conversion_reduction wfΣ bview bfound hNorm hInj hComparison context original bit local original_typed to_bit)
  as [T reduced].
 destruct (deep_red_term_parts reduced) as [red stop].
 pose (task := {| head_task_end := arithmetic_boolean boolean bit;head_task_red := red;head_task_stop := stop |}).
 pose proof (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated context original task
   (literal_nat_type boolean) original_typed) as run.
 assert (relevant : is_relevant typing Σ context (literal_nat_type boolean)).
 { eexists;split;[exact (arithmetic_boolean_type_typing bview bfound context local)|]. constructor;reflexivity. }
 specialize (run relevant).
 change (graph (TemplateSplit.step declarations (template_universes Σ))
   (split_local (request_whnf (trans_local context) (trans original)))
   (Some (trans (arithmetic_boolean boolean bit)))) in run.
 rewrite erased_context,original_erased in run;exact run.
Qed.


Lemma arithmetic_closed_certificate_total :
 proposal_total (arithmetic_closed_certificate declarations (template_universes Σ)
   valid_sort valid_instance frozen).
Proof.
 intro q. assert (runs : exists result,
   arithmetic_closed_certificate declarations (template_universes Σ) valid_sort valid_instance frozen q ↦ result).
 { destruct q as [request| | ];cbn [arithmetic_closed_certificate];try (eexists;apply hasdef_ret).
   destruct request;cbn [arithmetic_closed_certificate];try (eexists;apply hasdef_ret).
   destruct arithmetic_certificate_request;[|eexists;apply hasdef_ret].
   set (candidate := arithmetic_closed_candidate Γ t).
   destruct (negb (Ast.closedn 0 candidate) || eqb_template_term t candidate);[eexists;apply hasdef_ret|].
   destruct (arithmetic_head_boolean_family declarations declarations) as [boolean|] eqn:family;[|eexists;apply hasdef_ret].
   destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances Γ) as [result [context_run context_sound]].
   destruct result as [unit|];[destruct unit|exists None;now apply direct_bind_none].
   destruct context_sound as [[context [local erased_context]]].
   destruct (arithmetic_head_boolean_family_checked _ _ _ family) as [A checked].
   destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_local_boolean_check_correct wfΣ hInj hHeads hNorm hComparison declarations translated
    valid_sort valid_instance sorts instances boolean bmd bview bfound context t local)
    as [result [original_run original_sound]].
   rewrite erased_context in original_run.
   destruct result as [unit|];[destruct unit|exists None;eapply direct_bind_some;[exact context_run|now apply direct_bind_none]].
   destruct original_sound as [[original [original_typed original_erased]]].
   destruct (arithmetic_local_boolean_check_correct wfΣ hInj hHeads hNorm hComparison declarations translated
    valid_sort valid_instance sorts instances boolean bmd bview bfound [] candidate ltac:(constructor))
    as [result [candidate_run candidate_sound]].
   destruct result as [unit|];[destruct unit|exists None;eapply direct_bind_some;[exact context_run|];
     eapply direct_bind_some;[exact original_run|now apply direct_bind_none]].
   destruct candidate_sound as [[source [typed erased]]].
   pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
   assert (extended : wf_local Σ ([] ,,, context)) by (now rewrite app_context_nil_l).
   pose proof (weakening (gcc := gcc) Σ [] context source (literal_nat_type boolean) wfΣ extended typed) as typed_here.
   rewrite app_context_nil_l,(lift_closed _ 0 source closed) in typed_here.
   cbn [literal_nat_type lift0 lift] in typed_here.
   pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
   destruct (@direct_model_conversion_total cf gc pc pst Σ declarations _ comparison context original source
     (literal_nat_type boolean) Sort.type1 (sq original_typed) (sq typed_here)
     (sq (arithmetic_boolean_type_typing bview bfound context local))) as [answer [compared agrees]].
   rewrite erased_context,original_erased,erased in compared.
   destruct answer;[|exists None;eapply direct_bind_some;[exact context_run|];
     eapply direct_bind_some;[exact original_run|];eapply direct_bind_some;[exact candidate_run|];
     eapply hasdef_bind;[exact compared|apply hasdef_ret]].
   destruct (arithmetic_frozen_boolean_correct boolean bmd bview bfound source typed)
     as [result [evaluated correct]].
   rewrite erased in evaluated.
   destruct result as [b|].
   all: eexists;eapply direct_bind_some;[exact context_run|];
     eapply direct_bind_some;[exact original_run|];eapply direct_bind_some;[exact candidate_run|];
     eapply hasdef_bind;[exact compared|];cbn;unfold direct_bind;
     eapply hasdef_bind;[exact evaluated|apply hasdef_ret]. }
 destruct runs as [result [defined observed]];exact defined.
Qed.

End Refinement.
