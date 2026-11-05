(* Distributed under the terms of the MIT license. *)

(** * TemplateDeclarationUniformityReflection *)

From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(** Typed readers reflect declaration checking into marker-independent
    uniformity certificates, including every mutual member. SProp proofs
    remain opaque. Reader contracts support pending arities as well as
    completed environments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary
 PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionEnvironmentModel
  TemplateDirectInductiveCorrectness TemplateConversionBackend TemplateConversionSplitTotality
  TemplateDirectConversionModel TemplateNestedPositivityTypedChecker PartialFixpointGraph
  TemplateNestedPositivityReflection PCUICNestedPositivityAbstraction
  TemplateDirectPositivityReflection TemplateDirectPositivityReduction PCUICNestedPositivitySpec.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require PCUICUniformParameters PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICComparisonPositivity PCUICLiftSubst PCUICUniformDeclaration.
From MetaRocq.SafeChecker Require TemplateDeclarationUniformity TemplateNestedPositivitySoundness TemplateStagedEnvironment TemplateStagedTotality TemplateStagedReaders TemplateStagedConversion TemplateNestedPositivityChecker PCUICNestedPositivityNormalization TemplateDirectPositivity PartialFixpoint TemplateNestedPositivityTermination TemplateUniformityPrimitives TemplateStagedReduction.
From MetaRocq.Template Require Ast AstUtils.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import PCUICUniformParameters.
Import TemplateDeclarationUniformity TemplateNestedPositivitySoundness.

Definition declaration_uniform_certificate {cf:checker_flags}{gc:GuardChecker}
 Σ owner u members nrec :=
 declaration_source Σ owner.(inductive_mind) u
   (fun ind => Box (ind.(inductive_mind) = owner.(inductive_mind) /\ ind.(inductive_ind) < members))
   (nested_comparison_nonproof (cumulSpec0 typing) Σ)
   (nested_comparison_proof (cumulSpec0 typing) Σ)
   (fun Γ arg formal => ∑ A, cumulSpec0 typing Σ Γ Conv arg formal A) nrec.

(** Reader contracts cover both completed environments and pending mutual
    arities. They describe successful typed reads without reducing proof bodies. *)
Record declaration_uniform_reader_contract {cf:checker_flags}{gc:GuardChecker}
 (Σ:global_env_ext) (run:forall q,partial(template_split_response q)) : Prop := {
 declaration_source_classification : forall Γ t T, typing Σ Γ t T ->
   ∥∑ A s, typing Σ Γ t A * typing Σ Γ A (tSort s) *
     (nested_source_sort_with run (trans_local Γ) (trans t) ↦ Some s)∥;
 declaration_parameter_comparison : forall Γ args parameters,
   All(fun t=>∑ A,typing Σ Γ t A)args ->
   All(fun t=>∑ A,typing Σ Γ t A)parameters ->
   exists answer,
     nested_typed_uniform_with run (trans_local Γ) (map trans args) (map trans parameters) ↦ Some answer /\
     (answer=true <-> ∥All2(fun arg formal=>∑ A,typing Σ Γ arg A * cumulSpec0 typing Σ Γ Conv arg formal A) args parameters∥)
}.
Arguments declaration_source_classification {_ _ _ _} _ _ _ _ _.
Arguments declaration_parameter_comparison {_ _ _ _} _ _ _ _ _ _.

Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ) (hInj:Property1 Σ)
 (hComparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (view:template_positivity_view Σ declarations)
 (run:forall q,partial(template_split_response q))
 (reader:declaration_uniform_reader_contract Σ run).

Lemma declaration_source_nonproof Γ t T s (typed:typing Σ Γ t T)
 (classified:nested_source_sort_with run (trans_local Γ) (trans t) ↦ Some s)
 (nonproof:s<>sSProp) : ∥nested_typed_nonproof Σ Γ t∥.
Proof.
 destruct(declaration_source_classification reader Γ t T typed)as[[A[r[[inferred sorted]computed]]]].
 pose proof(nested_partial_result_unique _ _ _ computed classified)as same.
 injection same as same. subst r. apply sq. exists A,s. split;[split;assumption|exact nonproof].
Qed.

Lemma declaration_parameters_reflect Γ args parameters
 (left:All(fun t=>∑ A,typing Σ Γ t A)args)
 (right:All(fun t=>∑ A,typing Σ Γ t A)parameters)
 (execution:nested_typed_uniform_with run (trans_local Γ) (map trans args) (map trans parameters) ↦ Some true):
 ∥nested_typed_uniform_parameters Σ Γ args parameters∥.
Proof.
 destruct(declaration_parameter_comparison reader Γ args parameters left right)as[answer[computed correct]].
 pose proof(nested_partial_result_unique _ _ _ computed execution)as same.
 injection same as same. subst answer. destruct(proj1 correct eq_refl)as[converted].
 apply sq. eapply All2_impl;[exact converted|]. intros a b[A[typed compared]]. exists A. exact compared.
Qed.
Context (owner marker:inductive)(u:Instance.t)(members nrec:nat).

Theorem declaration_uniform_reflect : forall rawΓ parameters source output,
 declaration_uniform_raw declarations run owner marker u members nrec rawΓ parameters source output ->
 forall variables, parameters = map Ast.tRel variables ->
 forall Γ t T, typing Σ Γ t T -> trans t = source -> rawΓ = trans_local Γ ->
 All (fun a => ∑ A, typing Σ Γ a A) (map tRel variables) ->
 ∥ declaration_uniform_certificate Σ owner u members nrec (map tRel variables) Γ t ∥.
Proof.
 fix reflect 5. intros rawΓ parameters source output abstracted.
 destruct abstracted as
 [rawΓ parameters raw classified
 |rawΓ parameters raw s classified absent
 |rawΓ parameters raw ind args s classified nonproof decomposed same_block member uniform absent
 |rawΓ parameters raw ind v args output s classified nonproof decomposed different fields
 |rawΓ parameters na A B A' B' s classified nonproof domain body
 |rawΓ parameters na A B A' B' s classified nonproof domain body
 |rawΓ parameters raw next output s classified nonproof step rest];
 intros variables formal Γ original T typed erased ctx params; subst rawΓ.
 all: try (assert (notproof : ∥ nested_typed_nonproof Σ Γ original ∥) by
   (eapply declaration_source_nonproof; try eassumption; now rw erased);
   destruct notproof as [notproof]).
 - destruct(declaration_source_classification reader Γ original T typed)as[[A[s[[typedA sortA] computed]]]].
   rw erased in computed.
   pose proof(nested_partial_result_unique _ _ _ computed classified)as equal.
   inversion equal;subst s. apply sq,dus_proof. exists A. split;apply cumul_Refl;assumption.
 - apply sq, dus_closed. rw -no_ind_occ_trans erased. exact absent.
 - rw -erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj typed decomposed)
     as [inputs [shape arguments]]. subst original args parameters.
   rw firstn_map in uniform.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert (uniform' : nested_typed_uniform_with run (trans_local Γ) (map trans (firstn nrec inputs))
      (map trans (map tRel variables)) ↦ Some true).
   { rw map_map. exact uniform. }
   assert (converted : ∥ nested_typed_uniform_parameters Σ Γ (firstn nrec inputs) (map tRel variables) ∥).
   { eapply declaration_parameters_reflect; try eassumption. exact (All_firstn typed_inputs). }
   destruct converted as [conversions].
   pose proof (All_map_inv _ _ _ (forallb_All _ _ absent)) as free.
   apply sq, dus_recursive.
   + exact (box (conj same_block member)).
   + now apply nested_typed_nonproof_to_comparison.
   + exact conversions.
   + eapply All_impl; [exact free|]. intros t missing. constructor.
     rw -no_ind_occ_trans. exact missing.
 - rw -erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj typed decomposed)
     as [inputs [shape arguments]]. subst original.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert (converted : ∥ All (declaration_uniform_certificate Σ owner u members nrec
     (map tRel variables) Γ) inputs ∥).
   { clear typed erased decomposed classified nonproof notproof.
     revert inputs typed_inputs arguments. revert args output fields. fix list_reflect 3.
     intros args output fields. destruct fields as [|a b args output first remaining].
     - intros [|t inputs] checked equal; [|discriminate]. apply sq. constructor.
     - intros [|t inputs] checked equal; [discriminate|].
       cbn in equal. injection equal as head tail.
       destruct (nested_all_uncons checked) as [[U typed_t] premises].
       destruct (reflect _ _ _ _ first variables formal Γ t U typed_t head eq_refl params) as [one].
       destruct (list_reflect _ _ remaining inputs premises tail) as [others].
       apply sq. constructor; assumption. }
   destruct converted as [children]. apply sq, dus_inductive.
   + now apply nested_typed_nonproof_to_comparison.
   + exact different.
   + exact children.
 - destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A0 [B0 [[shape left] right]]]]]. subst original.
   destruct (reflect _ _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv (annotated_prod_decl typed)) left eq_refl params) as [abstractA].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rw formal. now rw nested_raw_lift_variables. }
   destruct (reflect _ _ _ _ body (map S variables) lifted _ B0 _
     (inversion_Prod_codom typed) right ltac:(change (TemplateBasicAst.mkdecl na None A :: trans_local Γ =
       TemplateBasicAst.mkdecl na None (trans A0) :: trans_local Γ); now rw left)
     ltac:(rw -nested_lift_variables; apply nested_typed_parameters_weaken;
       [exact wfΣ|exact (typing_wf_local (inversion_Prod_codom typed))|exact params])) as [abstractB].
   apply sq, dus_product.
   + now apply nested_typed_nonproof_to_comparison.
   + exact abstractA.
   + now rw nested_lift_variables.
 - destruct (nested_trans_lambda_inv _ _ _ _ erased)
     as [sa [sb [A0 [B0 [b0 [[shape left] right]]]]]]. subst original.
   destruct (nested_lambda_inputs typed) as [domain_typed body_typed].
   destruct (reflect _ _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv domain_typed) left eq_refl params) as [abstractA].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rw formal. now rw nested_raw_lift_variables. }
   destruct (reflect _ _ _ _ body (map S variables) lifted _ b0 _ body_typed right
     ltac:(change (TemplateBasicAst.mkdecl na None A :: trans_local Γ =
       TemplateBasicAst.mkdecl na None (trans A0) :: trans_local Γ); now rw left)
     ltac:(rw -nested_lift_variables; apply nested_typed_parameters_weaken;
       [exact wfΣ|exact (typing_wf_local body_typed)|exact params])) as [abstractB].
   apply sq, dus_lambda.
   + now apply nested_typed_nonproof_to_comparison.
   + exact abstractA.
   + now rw nested_lift_variables.
 - destruct (direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ typed
     ltac:(now rw erased)) as [[next_term [reduced next_erased]]].
   destruct (reflect _ _ _ _ rest variables formal Γ next_term T
     (positivity_step_typing wfΣ hInj (comparison_neutral_injectivity hComparison) _ _ _ reduced _ typed).1
     next_erased eq_refl params) as [certificate].
   apply sq. eapply dus_reduction.
   + now apply nested_typed_nonproof_to_comparison.
   + eapply pos_red_step; [exact reduced|apply pos_red_refl].
   + exact certificate.
Qed.

Corollary declaration_uniform_execution_reflect Γ variables t T output
 (typed : typing Σ Γ t T)
 (parameters : All (fun a => ∑ A, typing Σ Γ a A) (map tRel variables))
 (execution : declaration_uniform_abstraction declarations run owner marker u members nrec
   (trans_local Γ) (map Ast.tRel variables) (trans t) ↦ Some output) :
 ∥ declaration_uniform_certificate Σ owner u members nrec (map tRel variables) Γ t ∥.
Proof.
 destruct (declaration_uniform_sound declarations run owner marker u members nrec
   _ _ _ _ execution) as [checked].
 exact (declaration_uniform_reflect _ _ _ _ checked variables eq_refl Γ t T
   typed eq_refl eq_refl parameters).
Qed.
End Reflection.

(** * TemplateDeclarationUniformityReaders *)

Import PCUICPrimitiveFree.
(** Typed readers reflect declaration checking into marker-independent
    uniformity certificates, including every mutual member. SProp proofs
    remain opaque. Reader contracts support pending arities as well as
    completed environments. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
Import PCUICWeakeningTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectInductiveCorrectness TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel TemplateNestedPositivityTypedChecker PartialFixpointGraph TemplateNestedPositivityReflection PCUICNestedPositivityAbstraction TemplateDirectPositivityReflection TemplateDirectPositivityReduction PCUICNestedPositivitySpec.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import TemplateNestedPositivitySoundness TemplateNestedPositivityTypedChecker TemplateStagedEnvironment TemplateStagedTotality TemplateStagedReaders TemplateStagedConversion TemplateDirectConversionModel PartialFixpointGraph.
Import Util Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Readers.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 (hInj:Property1 Σ)(hNorm:TypingCertificates.DeepNormalizationIn Σ)
 (hComparison:DeclarativeComparisonInjectivity Σ).

Lemma declaration_completed_reader declarations
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations):
 declaration_uniform_reader_contract Σ
   (template_split_run declarations (template_universes Σ)).
Proof.
 constructor.
 - intros Γ t T typed. exact(nested_source_sort_total wfΣ hInj hNorm hComparison translated Γ t T typed).
 - intros Γ args parameters left right.
   exact(nested_typed_uniform_total wfΣ
     (completed_direct_conversion_contract wfΣ hInj (comparison_neutral_injectivity hComparison)
       hNorm hComparison declarations translated) Γ args parameters left right).
Qed.

Lemma declaration_staged_reader ds
 (translated:staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds):
 declaration_uniform_reader_contract Σ (staged_split_run ds (template_universes Σ)).
Proof.
 constructor.
 - intros Γ t T typed.
   destruct(staged_structural_reader_total wfΣ hInj (comparison_neutral_injectivity hComparison)
     hNorm hComparison ds translated t Γ T typed)as[A[inferred read]].
   destruct(annotated_typing_boundary (wfΣ:=wfΣ) inferred)as[s sorted].
   destruct(staged_structural_sort_total wfΣ hInj (comparison_neutral_injectivity hComparison)
     hNorm hComparison ds translated sorted)as[r[sortedA sortread]].
   apply sq. exists A,r. split;[split;assumption|].
   unfold nested_source_sort_with. eapply hasdef_bind.
   + exact(staged_split_graph_value ds (template_universes Σ) _ _ read).
   + exact(staged_split_graph_value ds (template_universes Σ) _ _ sortread).
 - intros Γ args parameters left right.
   exact(nested_typed_uniform_total wfΣ
     (staged_direct_conversion_contract wfΣ hInj (comparison_neutral_injectivity hComparison)
       hNorm hComparison ds translated) Γ args parameters left right).
Qed.
End Readers.

(** * TemplateDeclarationUniformityTotal *)

Import PCUICPrimitiveFree.
(** Totality of typed preferred abstraction and exhaustive candidate generation
    on typed original sources. SProp leaves do not traverse proof bodies. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedSpine PCUICTelescopeWf.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness TemplateNestedPositivityReflection PCUICNestedPositivityNormalization PCUICNestedPositivityAbstraction PCUICNestedPositivitySpec TemplateDirectInductiveCorrectness TemplateDirectPositivity TemplateDirectPositivityReflection TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateConversionTwoContexts TemplateDirectConversionModel PartialFixpoint PartialFixpointGraph.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import TemplateDeclarationUniformity TemplateNestedPositivityTermination.
Section RawTotal.
Context(declarations:Ast.Env.global_declarations)
 (run:forall q,partial(template_split_response q))(owner marker:inductive)(u:Instance.t)(members nrec:nat).
Let preferred:=declaration_uniform_body declarations run owner marker u members nrec.
Lemma declaration_uniform_arguments_total Γ ps args:
 All(fun t=>exists result,graph preferred(Γ,(ps,t))result)args->
 exists result,orec_returns preferred(nested_typed_abstraction_args Γ ps args)result.
Proof.
 intro ready. induction ready as[|a args[first checked]ready[rest tail]].
 - exists(Some []). constructor.
 - cbn[nested_typed_abstraction_args]. destruct first as[first|].
   + eexists. eapply returns_call;[exact checked|]. eapply orec_returns_bind;[exact tail|constructor].
   + exists None. eapply returns_call;[exact checked|constructor].
Qed.
Lemma declaration_uniform_nonproof_total Γ ps t
 (children:forall q,nested_typed_call_descent declarations q(Γ,(ps,t))->exists result,graph preferred q result)
 (uniform:forall ind v args,AstUtils.decompose_app t=(Ast.tInd ind v,args)->
   exists answer,nested_typed_uniform_with run Γ(firstn nrec args)ps ↦ Some answer):
 exists result,orec_returns preferred(declaration_uniform_nonproof declarations run owner marker u members nrec Γ ps t)result.
Proof.
 unfold declaration_uniform_nonproof.
 destruct(template_no_ind_occ owner.(inductive_mind) t)eqn:closed;[eexists;constructor|].
 assert(reduce:exists result,orec_returns preferred
   (match direct_positivity_reduct declarations t with
    |Some next=>nested_typed_abstraction_call Γ ps next o_ret
    |None=>o_ret (if template_no_ind_occ owner.(inductive_mind)t then Some t else None) end)result).
 { destruct(direct_positivity_reduct declarations t)as[next|]eqn:step.
   - destruct(children _ (ntcd_reduction _ _ _ _ _ step))as[result checked].
     eexists. eapply returns_call;[exact checked|constructor].
   - eexists. constructor. }
 assert(fallback:exists result,orec_returns preferred
  (let '(head,args):=AstUtils.decompose_app t in
   match head with
   |Ast.tInd ind v=>
     if eqb ind.(inductive_mind)owner.(inductive_mind)then
       if Nat.ltb ind.(inductive_ind) members && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)ps))(fun answer=>
           o_ret(match answer with|Some true=>Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args))|_=>None end))
       else o_ret None
     else orec_bind(nested_typed_abstraction_args Γ ps args)
       (fun results=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v))results))
   |_=>match direct_positivity_reduct declarations t with
     |Some next=>nested_typed_abstraction_call Γ ps next o_ret
     |None=>o_ret (if template_no_ind_occ owner.(inductive_mind)t then Some t else None) end end)result).
 { destruct(AstUtils.decompose_app t)as[head args]eqn:shape.
   destruct head;try exact reduce.
   destruct(eqb ind.(inductive_mind)owner.(inductive_mind)).
   - destruct(Nat.ltb ind.(inductive_ind) members && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args).
     + destruct(uniform _ _ _ eq_refl)as[answer checked]. eexists.
       eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact checked|constructor].
     + eexists. constructor.
   - assert(ready:All(fun a=>exists result,graph preferred(Γ,(ps,a))result)args).
     { apply In_All. intros a member. apply children. eapply ntcd_argument;eassumption. }
     destruct(declaration_uniform_arguments_total _ _ _ ready)as[result checked].
     eexists. eapply orec_returns_bind;[exact checked|constructor]. }
 rw closed in fallback. destruct t;try exact fallback.
 all: destruct(children _ (ltac:(apply ntcd_product_domain||apply ntcd_lambda_domain)))as[[left|]checked].
  all: try(exists None;eapply returns_call;[exact checked|constructor]).
  all: destruct(children _ (ltac:(apply ntcd_product_body||apply ntcd_lambda_body)))as[right checked_right].
  all: eexists;eapply returns_call;[exact checked|];eapply returns_call;[exact checked_right|constructor].
Qed.
End RawTotal.
Section Typed.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){hretroW:RetroknowledgeWellformed Σ}(injectivity:Property1 Σ)
 (normalization:TypingCertificates.DeepNormalizationIn Σ)(comparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (view:template_positivity_view Σ declarations)
 (run:forall q,partial(template_split_response q))
 (reader:declaration_uniform_reader_contract Σ run).
Lemma declaration_uniform_call_reflect q parent(step:nested_typed_call_descent declarations q parent):
 forall Γ ps source T,typing Σ Γ source T->All(fun p=>∑ U,typing Σ Γ p U)ps->
 parent=(trans_local Γ,(map trans ps,trans source))->
 ∥∑ Δ child U formals,nested_source_descent Σ(Δ,child)(Γ,source)*
   (typing Σ Δ child U*(All(fun p=>∑ V,typing Σ Δ p V)formals*
     (q=(trans_local Δ,(map trans formals,trans child)))))∥.
Proof.
 destruct step as[rawΓ rawps na A B|rawΓ rawps na A B|
   rawΓ rawps na A B|rawΓ rawps na A B|rawΓ rawps t ind u args a shape member|
   rawΓ rawps t next step];intros Γ ps source T typed parameters erased;
   injection erased as ctx params source_eq;subst rawΓ rawps.
 - destruct(template_trans_product_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[body[[-> left]right]]]]].
   apply sq. exists Γ,domain,(tSort sa),ps. split;[constructor|]. split.
   + exact(unlift_TypUniv(annotated_prod_decl typed)).
   + split;[exact parameters|]. now rw left.
 - destruct(template_trans_product_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[body[[-> left]right]]]]].
   pose proof(inversion_Prod_codom typed)as body_typed.
   apply sq. exists(vass na sa domain::Γ),body,(tSort sb),(map(lift 1 0)ps). split;[constructor|]. split;[exact body_typed|]. split.
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local body_typed)|exact parameters].
   + rw nested_trans_lifted_parameters. rw -left -right. reflexivity.
 - destruct(nested_trans_lambda_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[cache[body[[-> left]right]]]]]].
   destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   apply sq. exists Γ,domain,(tSort sa),ps. split;[constructor|]. split.
   + exact(unlift_TypUniv domain_typed).
   + split;[exact parameters|]. now rw left.
 - destruct(nested_trans_lambda_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[cache[body[[-> left]right]]]]]].
   destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   apply sq. exists(vass na sa domain::Γ),body,cache,(map(lift 1 0)ps). split;[constructor|]. split;[exact body_typed|]. split.
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local body_typed)|exact parameters].
   + rw nested_trans_lifted_parameters. rw -left -right. reflexivity.
 - subst t. destruct(template_trans_inductive_inv valid injectivity typed shape)as[actual[-> arguments]].
   rw -arguments in member. apply in_map_iff in member. destruct member as[child[same member]].
   destruct(All_In _ _ _ member(nested_inductive_arguments typed))as[[U checked]].
   apply sq. exists Γ,child,U,ps. split;[now constructor|]. split;[exact checked|]. split;[exact parameters|]. now rw same.
 - subst t. destruct(direct_positivity_reduct_sound valid injectivity view _ _ _ _ typed step)as[[child[reduced erased]]].
   apply sq. exists Γ,child,T,ps. split;[now constructor|]. split.
   + exact(positivity_step_typing valid injectivity (comparison_neutral_injectivity comparison) _ _ _ reduced _ typed).1.
   + split;[exact parameters|]. now rw erased.
Qed.

Context(owner marker:inductive)(u:Instance.t)(members nrec:nat).
Let preferred:=declaration_uniform_body declarations run owner marker u members nrec.
Theorem declaration_uniform_accessible Γ t
 (accessible:Acc(nested_typed_source_descent Σ)(Γ,t)):
 forall T ps,typing Σ Γ t T->All(fun p=>∑ U,typing Σ Γ p U)ps->
 exists result,graph preferred(trans_local Γ,(map trans ps,trans t))result.
Proof.
 remember(Γ,t)as state eqn:same in accessible. revert Γ t same.
 induction accessible as[state smaller ih]. intros Γ t same T ps typed parameters. subst state.
 destruct(declaration_source_classification reader Γ t T typed)
   as[[A[s[[inferred sorted]classified]]]].
 assert(nonproof:s<>sSProp->nested_typed_nonproof Σ Γ t).
 { intro relevant. exists A,s. split;[split;assumption|exact relevant]. }
 assert(ready: s<>sSProp->forall q,
   nested_typed_call_descent declarations q(trans_local Γ,(map trans ps,trans t))->
   exists result,graph preferred q result).
 { intros relevant q edge.
   destruct(declaration_uniform_call_reflect _ _ edge Γ ps t T typed parameters eq_refl)
     as[[Δ[child[U[formals[step[checked[params erased]]]]]]]].
   subst q. eapply(ih(Δ,child));[split;[exact step|exact(sq(nonproof relevant))]|reflexivity|exact checked|exact params]. }
 assert(uniform:forall ind v args,AstUtils.decompose_app(trans t)=(Ast.tInd ind v,args)->
   exists answer,nested_typed_uniform_with run(trans_local Γ)(firstn nrec args)(map trans ps) ↦ Some answer).
 { intros ind v args shape.
   destruct(template_trans_inductive_inv valid injectivity typed shape)as[actual[shapeT shapeArgs]].
   subst t. rw -shapeArgs firstn_map.
   destruct(declaration_parameter_comparison reader Γ(firstn nrec actual)ps ltac:(apply All_firstn;exact(nested_inductive_arguments typed))parameters)
     as[answer[computed correct]]. exists answer. exact computed. }
 destruct s.
 - eexists. apply orec_returns_graph. cbn[preferred declaration_uniform_body].
   eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|constructor].
 - destruct(declaration_uniform_nonproof_total declarations run owner marker u members nrec _ _ _
     (ready (ltac:(discriminate)))uniform)as[result executed].
   exists result. apply orec_returns_graph. cbn[preferred declaration_uniform_body].
   eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|exact executed].
 - destruct(declaration_uniform_nonproof_total declarations run owner marker u members nrec _ _ _
     (ready (ltac:(discriminate)))uniform)as[result executed].
   exists result. apply orec_returns_graph. cbn[preferred declaration_uniform_body].
   eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|exact executed].
Qed.

Theorem declaration_uniform_total Γ t T ps (typed:typing Σ Γ t T)
 (parameters:All(fun p=>∑ U,typing Σ Γ p U)ps):
 exists result,declaration_uniform_abstraction declarations run owner marker u members nrec
   (trans_local Γ)(map trans ps)(trans t) ↦ result.
Proof.
 destruct(declaration_uniform_accessible Γ t
   (nested_typed_source_accessible valid injectivity normalization comparison _ _ _ typed)
   T ps typed parameters)as[result executed].
 exists result. now apply computational_pfix_graph_iff.
Qed.

(** ** Completeness of the declaration check

    Every certified source is accepted by a completed execution. Classification
    is total on typed sources, so a proof certificate cannot be classified as
    a non-proof. The checker's reduction is the translation of the deterministic
    positivity step, and products, abstractions and inductive applications have
    no steps, so the reductions of a certificate are exactly those the checker
    performs. *)
Lemma declaration_uniform_nonproof_reduct Γ ps t next
 (step:direct_positivity_reduct declarations t=Some next):
 declaration_uniform_nonproof declarations run owner marker u members nrec Γ ps t =
 if template_no_ind_occ owner.(inductive_mind) t then o_ret(Some t)
 else nested_typed_abstraction_call Γ ps next o_ret.
Proof.
 unfold declaration_uniform_nonproof. destruct(template_no_ind_occ _ t);[reflexivity|].
 destruct t; try discriminate step; cbn[AstUtils.decompose_app]; try now rw step.
 destruct t. all: try (now rw step). all: discriminate step.
Qed.

Lemma declaration_uniform_nonproof_inductive Γ ps t ind v args
 (shape:AstUtils.decompose_app t=(Ast.tInd ind v,args)):
 declaration_uniform_nonproof declarations run owner marker u members nrec Γ ps t =
 if template_no_ind_occ owner.(inductive_mind) t then o_ret(Some t) else
 (if eqb ind.(inductive_mind)owner.(inductive_mind)then
   if Nat.ltb ind.(inductive_ind) members && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
     orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)ps))(fun uniform=>
       o_ret(match uniform with Some true=>Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args))|_=>None end))
   else o_ret None
 else orec_bind(nested_typed_abstraction_args Γ ps args)(fun args=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v))args))).
Proof.
 unfold declaration_uniform_nonproof. destruct(template_no_ind_occ _ t);[reflexivity|].
 destruct t; cbn[AstUtils.decompose_app]in shape; try discriminate; inversion shape; subst; reflexivity.
Qed.

Lemma declaration_uniform_node Γ ps t T result
 (typed:typing Σ Γ t T)
 (execution:graph preferred(trans_local Γ,(map trans ps,trans t))result):
 result=Some(trans t) \/
 (∥nested_typed_nonproof Σ Γ t∥ /\
  orec_returns preferred(declaration_uniform_nonproof declarations run owner marker u members nrec
    (trans_local Γ)(map trans ps)(trans t))result).
Proof.
 destruct(declaration_source_classification reader Γ t T typed)as[[A[s[[inferred sorted]classified]]]].
 apply orec_graph_returns in execution. cbn[preferred declaration_uniform_body]in execution.
 apply orec_returns_bind_inv in execution as [observed [read returned]].
 apply nested_candidate_lift_inv in read.
 pose proof(nested_partial_result_unique _ _ _ read classified)as same. subst observed.
 destruct s.
 - left. apply orec_returns_ret_inv in returned. now symmetry.
 - right. split;[|exact returned]. apply sq. exists A,sProp. split;[split;assumption|discriminate].
 - right. split;[|exact returned]. apply sq. exists A,(sType t0). split;[split;assumption|discriminate].
Qed.

Theorem declaration_uniform_complete : forall ps Γ t,
 declaration_uniform_certificate Σ owner u members nrec ps Γ t ->
 forall T, typing Σ Γ t T -> All(fun p=>∑ U,typing Σ Γ p U)ps ->
 forall result, graph preferred(trans_local Γ,(map trans ps,trans t))result -> result<>None.
Proof.
 fix complete 4. intros ps Γ t certificate T typed parameters result execution.
 destruct certificate as [ps Γ t opaque|ps Γ t absent|ps Γ ind args head relevant same absent|
   ps Γ ind v args relevant foreign children|ps Γ na sA sB A B relevant domain codomain|
   ps Γ na sA sB A B b relevant domain body|ps Γ t reduct relevant reduced rest].
 - destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[[nonproof] _]];[discriminate|].
   exfalso. destruct opaque as[P[self prop]].
   exact(nested_typed_nonproof_excludes_proof valid injectivity normalization Γ t P nonproof
     (cumul_typing valid Γ Conv t t P self).1 (cumul_typing valid Γ Conv P P (tSort sSProp) prop).1).
 - destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[_ returned]];[discriminate|].
   unfold declaration_uniform_nonproof in returned. rw no_ind_occ_trans absent in returned.
   apply orec_returns_ret_inv in returned. now subst.
 - destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[_ returned]];[discriminate|].
   assert(shape:AstUtils.decompose_app(trans(tInd ind u args))=(Ast.tInd ind u,map trans args)).
   { cbn[trans]. apply AstUtils.decompose_app_mkApps. reflexivity. }
   rw(declaration_uniform_nonproof_inductive _ _ _ _ _ _ shape)in returned.
   destruct(template_no_ind_occ _ _);[apply orec_returns_ret_inv in returned;now subst|].
   destruct head as [[same_mind member]].
   assert(free:forallb(template_no_ind_occ owner.(inductive_mind))(map trans args)=true).
   { clear -absent. induction absent as [|a args [h] rest ih];[reflexivity|]. cbn. now rw no_ind_occ_trans h ih. }
   rw same_mind !eqb_refl (proj2 (Nat.ltb_lt _ _) member) free in returned. cbn[andb] in returned.
   apply orec_returns_bind_inv in returned as [answer [compared returned]].
   apply nested_candidate_lift_inv in compared. rw firstn_map in compared.
   destruct(declaration_parameter_comparison reader Γ (firstn nrec args) ps
     ltac:(apply All_firstn;exact(nested_inductive_arguments typed)) parameters) as [b [computed correct]].
   assert(b=true) as ->.
   { apply correct. apply sq. eapply All2_impl;[exact same|]. intros a f [A c]. exists A.
     split;[exact(cumul_typing valid Γ Conv a f A c).1|exact c]. }
   pose proof(nested_partial_result_unique _ _ _ compared computed) as ->.
   apply orec_returns_ret_inv in returned. now subst.
 - destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[_ returned]];[discriminate|].
   assert(shape:AstUtils.decompose_app(trans(tInd ind v args))=(Ast.tInd ind v,map trans args)).
   { cbn[trans]. apply AstUtils.decompose_app_mkApps. reflexivity. }
   rw(declaration_uniform_nonproof_inductive _ _ _ _ _ _ shape)in returned.
   destruct(template_no_ind_occ _ _);[apply orec_returns_ret_inv in returned;now subst|].
   destruct(eqb_spec ind.(inductive_mind) owner.(inductive_mind));[contradiction|].
   apply orec_returns_bind_inv in returned as [outputs [fields returned]].
   apply orec_returns_ret_inv in returned. subst result.
   enough(outputs<>None) by (destruct outputs;[discriminate|contradiction]).
   pose proof(nested_inductive_arguments typed)as typed_args.
   clear shape typed execution relevant foreign.
   revert args children typed_args outputs fields. fix traverse 2.
   intros args children typed_args outputs fields.
   destruct children as [|a args head tail].
   + cbn in fields. apply orec_returns_ret_inv in fields. now subst.
   + cbn[map nested_typed_abstraction_args] in fields.
     apply orec_returns_call_inv in fields as [first [first_exec continuation]].
     destruct(nested_all_uncons typed_args) as [[U typed_a] remaining].
     destruct first as [o|];[|exfalso; exact(complete _ _ _ head _ typed_a parameters _ first_exec eq_refl)].
     apply orec_returns_bind_inv in continuation as [others [others_exec returned]].
     apply orec_returns_ret_inv in returned. subst outputs.
     destruct others as [others|];[discriminate|exact(traverse _ tail remaining _ others_exec)].
 - destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[_ returned]];[discriminate|].
   cbn[trans] in returned. unfold declaration_uniform_nonproof in returned.
   destruct(template_no_ind_occ _ _);[apply orec_returns_ret_inv in returned;now subst|].
   apply orec_returns_call_inv in returned as [left [left_exec continuation]].
   destruct left as [left|];
     [|exfalso;exact(complete _ _ _ domain _ (unlift_TypUniv(annotated_prod_decl typed)) parameters _ left_exec eq_refl)].
   apply orec_returns_call_inv in continuation as [right [right_exec returned]].
   apply orec_returns_ret_inv in returned. subst result.
   destruct right as [right|];[discriminate|exfalso].
   refine(complete _ _ _ codomain _ (inversion_Prod_codom typed) _ _ _ eq_refl).
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local(inversion_Prod_codom typed))|exact parameters].
   + rw nested_trans_lifted_parameters. exact right_exec.
 - destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[_ returned]];[discriminate|].
   destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   cbn[trans] in returned. unfold declaration_uniform_nonproof in returned.
   destruct(template_no_ind_occ _ _);[apply orec_returns_ret_inv in returned;now subst|].
   apply orec_returns_call_inv in returned as [left [left_exec continuation]].
   destruct left as [left|];
     [|exfalso;exact(complete _ _ _ domain _ (unlift_TypUniv domain_typed) parameters _ left_exec eq_refl)].
   apply orec_returns_call_inv in continuation as [right [right_exec returned]].
   apply orec_returns_ret_inv in returned. subst result.
   destruct right as [right|];[discriminate|exfalso].
   refine(complete _ _ _ body _ body_typed _ _ _ eq_refl).
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local body_typed)|exact parameters].
   + rw nested_trans_lifted_parameters. exact right_exec.
 - pose proof(complete _ _ _ rest) as following. clear relevant.
   change(positivity_reduction Σ Γ t reduct)in reduced. clear rest.
   revert following T typed result execution.
   induction reduced as [t|t t1 t2 step reduced ih]; intros following T typed result execution.
   + exact(following _ typed parameters _ execution).
   + destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[_ returned]];[discriminate|].
     pose proof(direct_positivity_step_trans valid view _ _ _ step _ typed) as reduct.
     rw(declaration_uniform_nonproof_reduct _ _ _ _ reduct)in returned.
     destruct(template_no_ind_occ _ _);[apply orec_returns_ret_inv in returned;now subst|].
     apply orec_returns_call_inv in returned as [next [next_exec returned]].
     apply orec_returns_ret_inv in returned. subst next.
     exact(ih following _ (positivity_step_typing valid injectivity (comparison_neutral_injectivity comparison) _ _ _ step _ typed).1 _ next_exec).
Qed.

Corollary declaration_uniform_abstraction_complete Γ ps t T result
 (certificate:declaration_uniform_certificate Σ owner u members nrec ps Γ t)
 (typed:typing Σ Γ t T)(parameters:All(fun p=>∑ U,typing Σ Γ p U)ps)
 (execution:declaration_uniform_abstraction declarations run owner marker u members nrec
   (trans_local Γ)(map trans ps)(trans t) ↦ result):
 result<>None.
Proof.
 exact(declaration_uniform_complete ps Γ t certificate T typed parameters result
   (proj2(computational_pfix_graph_iff _ _ _)execution)).
Qed.
End Typed.

(** * TemplateDeclarationUniformityChecked *)

Import PCUICPrimitiveFree.
(** Typed readers reflect declaration checking into marker-independent
    uniformity certificates, including every mutual member. SProp proofs
    remain opaque. Reader contracts support pending arities as well as
    completed environments. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
Import PCUICWeakeningTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectInductiveCorrectness TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel TemplateNestedPositivityTypedChecker PartialFixpointGraph TemplateNestedPositivityReflection PCUICNestedPositivityAbstraction TemplateDirectPositivityReflection TemplateDirectPositivityReduction PCUICNestedPositivitySpec.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICUniformParameters PCUICGuardSpecification PCUICTelescopeWf PCUICComparisonPositivity PCUICLiftSubst.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateUniformityPrimitives TemplateDeclarationUniformity TemplateStagedEnvironment TemplateStagedConversion TemplateStagedReduction TemplateNestedPositivityReflection TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma declaration_uniform_checked_setup (Σ:global_env) declarations kn md raw i body cd
 (prefix:trans_global_decls Σ.(PCUICEnvironment.declarations)=Some declarations)
 (block:trans_minductive_body kn md=Some raw):
 declaration_uniform_constructor declarations (nested_positivity_environment_of Σ) kn raw i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) =
 if Nat.leb md.(ind_npars_rec) md.(ind_npars) then
 let staged:=stage_arities declarations kn (trans_mutual_signature md) in
 p_bind (declaration_uniform_abstraction (staged_completed_view staged)
   (staged_split_run staged (template_universes (arities_env (Σ,md.(ind_universes)) kn md)))
   (mkInd kn i) (mkInd kn i) (abstract_ind_instance md) #|md.(ind_bodies)| md.(ind_npars_rec)
   (trans_local (smash_context [] md.(ind_params)))
   (map Ast.tRel (firstn md.(ind_npars_rec) (List.rev (seq 0 md.(ind_npars)))))
   (trans (uniform_constructor_source kn md i body cd)))
   (fun result=>p_ret(match result with Some _=>true|None=>false end))
 else p_ret false.
Proof.
 destruct(nested_translated_block_data _ _ _ block)as[params[instance count]].
 destruct(declaration_uniform_translated_metadata _ _ _ block)as[recursive_count members].
 assert(universes:raw.(Ast.Env.ind_universes)=md.(ind_universes)).
 { unfold trans_minductive_body in block. destruct(map_option_out _);cbn in block;
   inversion block;reflexivity. }
 unfold declaration_uniform_constructor.
 rw (completed_mutual_signature_trans _ _ _ block) recursive_count count params instance members universes
   nested_typed_parameter_context_trans firstn_map
   (declaration_uniform_source_trans kn md i body cd raw block).
 rw (staged_quot_names_translated _ _ (stage_arities_translation (Σ,md.(ind_universes)) declarations kn md prefix)).
 reflexivity.
Qed.

Section CheckedConstructors.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 (Σ:global_env) declarations kn md raw
 (prefix:trans_global_decls Σ.(PCUICEnvironment.declarations)=Some declarations)
 (block:trans_minductive_body kn md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars)).
Let stagedΣ := arities_env (Σ,md.(ind_universes)) kn md.
Context (formed:wf stagedΣ){hretroW:RetroknowledgeWellformed stagedΣ}
 (injectivity:Property1 stagedΣ)(normalization:TypingCertificates.DeepNormalizationIn stagedΣ)
 (comparison:DeclarativeComparisonInjectivity stagedΣ).
Let staged := stage_arities declarations kn (trans_mutual_signature md).
Let translated := stage_arities_translation (Σ,md.(ind_universes)) declarations kn md prefix.
Let run := staged_split_run staged (template_universes stagedΣ).
Let reader := declaration_staged_reader formed injectivity normalization comparison staged translated.
Let view := template_environment_positivity_view (staged_environment_view formed staged translated).
Let variables := firstn md.(ind_npars_rec) (List.rev (seq 0 md.(ind_npars))).

Lemma declaration_checked_constructor_sound i body cd levels
 (checked:on_constructor (lift_typing typing) (Σ,md.(ind_universes)) kn md i body body.(ind_indices) cd levels)
 (execution:declaration_uniform_constructor declarations (nested_positivity_environment_of Σ) kn raw i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) ↦ true):
 ∥constructor_uniform (cumulSpec0 typing) (Σ,md.(ind_universes)) kn md cd.(cstr_type)∥.
Proof.
 rw (declaration_uniform_checked_setup Σ declarations kn md raw i body cd prefix block) in execution.
 destruct(Nat.leb md.(ind_npars_rec) md.(ind_npars));
   [|apply uniform_return_observation in execution;discriminate].
 apply uniform_bind_observation in execution as [[output|][computed returned]];
   [|apply uniform_return_observation in returned;discriminate].
 destruct(declaration_uniform_source_typed _ _ _ _ _ _ _ formed checked)as[T typed].
 pose proof(nested_formal_prefix_typed _ md.(ind_npars_rec)(typing_wf_local typed))as parameters.
 rw smash_context_length /= count in parameters.
 destruct(declaration_uniform_execution_reflect formed injectivity comparison view run reader
   (mkInd kn i)(mkInd kn i)(abstract_ind_instance md)#|md.(ind_bodies)|md.(ind_npars_rec)
   _ variables _ T output typed parameters computed)as[certificate].
 apply sq. exists (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort)(cstr_concl kn md i cd)),
   (it_sort_of_prod cd.(cstr_args) body.(ind_sort)). split.
 - constructor. exact(cstr_eq checked).
 - unfold constructor_uniform_source.
   rw (nested_constructor_formal_parameters _ _ _ count). exact certificate.
Qed.

Lemma declaration_checked_constructor_total i body cd levels
 (checked:on_constructor (lift_typing typing) (Σ,md.(ind_universes)) kn md i body body.(ind_indices) cd levels):
 exists answer,declaration_uniform_constructor declarations (nested_positivity_environment_of Σ) kn raw i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) ↦ answer.
Proof.
 rw (declaration_uniform_checked_setup Σ declarations kn md raw i body cd prefix block).
 destruct(Nat.leb md.(ind_npars_rec) md.(ind_npars));[|exists false;apply hasdef_ret].
 destruct(declaration_uniform_source_typed _ _ _ _ _ _ _ formed checked)as[T typed].
 pose proof(nested_formal_prefix_typed _ md.(ind_npars_rec)(typing_wf_local typed))as parameters.
 rw smash_context_length /= count in parameters.
 destruct(declaration_uniform_total formed injectivity normalization comparison view run reader
   (mkInd kn i)(mkInd kn i)(abstract_ind_instance md)#|md.(ind_bodies)|md.(ind_npars_rec)
   _ _ T (map tRel variables) typed parameters)as[result computed].
 exists(match result with Some _=>true|None=>false end).
 eapply hasdef_bind;[|apply hasdef_ret].
 rw map_map in computed. exact computed.
Qed.

Lemma declaration_checked_block_sound
 (checked:on_inductive (lift_typing typing) (Σ,md.(ind_universes)) kn md)
 (execution:declaration_uniform_block declarations (nested_positivity_environment_of Σ) kn raw ↦ true):
 forall i body,nth_error md.(ind_bodies) i=Some body ->
 forall cd,In cd body.(ind_ctors) ->
 ∥constructor_uniform (cumulSpec0 typing) (Σ,md.(ind_universes)) kn md cd.(cstr_type)∥.
Proof.
 unfold declaration_uniform_block in execution.
 destruct(Nat.leb _ _);[|apply uniform_return_observation in execution;discriminate].
 intros i body member cd present.
 destruct(All2_nth_error_Some i body (declaration_uniform_translated_bodies _ _ _ block) member)
   as[rawbody[rawmember related]].
 pose proof(declaration_uniform_bodies_observed _ _ _ _ _ _ execution i rawbody rawmember)as body_run.
 cbn in body_run.
 rw(declaration_uniform_translated_constructors _ _ _ _ _ _ related)in body_run.
 pose proof(declaration_uniform_constructors_observations _ _ _ _ _ _ body_run
   _ (in_map _ _ _ present))as constructor_run.
 pose proof(Alli_nth_error _ _ _ _ _ _ (onInductives checked) member)as typed_body.
 cbn in typed_body.
 destruct(All2_In _ _ _ cd present (onConstructors typed_body))as[[levels constructor]].
 exact(declaration_checked_constructor_sound _ _ _ _ constructor constructor_run).
Qed.

Lemma declaration_checked_block_total
 (checked:on_inductive (lift_typing typing) (Σ,md.(ind_universes)) kn md):
 exists answer,declaration_uniform_block declarations (nested_positivity_environment_of Σ) kn raw ↦ answer.
Proof.
 unfold declaration_uniform_block.
 destruct(Nat.leb _ _);[|exists false;apply hasdef_ret].
 apply declaration_uniform_bodies_total.
 intros i rawbody member rawcd present.
 destruct(All2_nth_error_Some_r i rawbody (declaration_uniform_translated_bodies _ _ _ block) member)
   as[body[bodymember related]].
 rw(declaration_uniform_translated_constructors _ _ _ _ _ _ related)in present.
 apply in_map_iff in present as[cd[<- present]].
 pose proof(Alli_nth_error _ _ _ _ _ _ (onInductives checked) bodymember)as typed_body.
 cbn in typed_body|-*.
 destruct(All2_In _ _ _ cd present (onConstructors typed_body))as[[levels constructor]].
 exact(declaration_checked_constructor_total _ _ _ _ constructor).
Qed.
End CheckedConstructors.
