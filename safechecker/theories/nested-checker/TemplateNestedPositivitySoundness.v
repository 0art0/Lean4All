From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedPositivityRawSoundness *)

(** Accepted executions produce structural raw positivity certificates. The
    certificate records original abstraction/uniformity, a fresh symbolic head,
    an admissible prefix, and every instantiated constructor. The PCUIC interpretation
    of symbolic fields is in TemplateNestedPositivityFieldInterpretation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateIndCheck.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectPositivity TemplateNestedPositivityChecker.
From Partial Require Import Util Partial PFix.
From MetaRocq.Common Require config.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICCaseInstantiation PCUICGuardSpecification PCUICGlobalEnv PCUICInduction PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedSpine PCUICPrimitiveFree PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICAnnotatedCumulTyping PCUICNestedPositivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction PCUICNormalComparisonSteps.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateNestedPositivityReflection TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations PCUICNestedPositivitySpec PCUICNestedPositivityTransport TemplateNestedPositivityTypedChecker TemplateDirectPositivity TemplateDirectInductive TemplateDirectConstructorCheck TemplateBlockReadback TemplateConversionTwoContexts TemplateDirectInductiveCorrectness TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel PCUICNestedPositivityAbstraction TemplateConstructorReadback.
From Stdlib Require ssreflect ssrbool Lia.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp PCUICClosedTyp.
From MetaRocq.PCUIC Require PCUICWfUniverses PCUICCumulativitySpec PCUICCtxInst PCUICAnnotatedSmash PCUICLiftSubst PCUICUnivSubst PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICSubslet PCUICContextSelfInstantiation PCUICConstructorObserver.
From MetaRocq.SafeChecker Require TemplateConversionAgreements.
From MetaRocq.PCUIC Require PCUICAbstractUniverseIdentity.
Local Open Scope type_scope.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition nested_raw_open_valid kn depth ind u args md body :=
 let actual := firstn md.(Ast.Env.ind_npars) args in
 let nrec := nested_template_prefix kn actual in
 let singleton := match md.(Ast.Env.ind_bodies) with [_] => true | _ => false end in
 singleton && Nat.eqb ind.(inductive_ind) 0 && negb (eqb ind.(inductive_mind) kn) &&
 Nat.eqb md.(Ast.Env.ind_npars) (template_assumptions md.(Ast.Env.ind_params)) &&
 Nat.eqb #|args| (md.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices)) &&
 nested_template_indices kn u md.(Ast.Env.ind_params) actual body.(Ast.Env.ind_indices) &&
 forallb (nested_template_absent kn depth) (skipn nrec args) &&
 Ast.closedn depth (Ast.mkApps (Ast.tInd ind u) args).

Section RawJudgments.
Context (declarations : Ast.Env.global_declarations) (kn : kername)
 (instance : Instance.t) (arities : list nat).
Context (abstraction : inductive -> inductive -> Ast.Env.mutual_inductive_body -> nat -> Ast.term -> Ast.term -> Type).
Inductive nested_raw_argument_using : list nested_template_head -> list bool -> nat -> Ast.term -> Type :=
| nrp_closed heads rec depth t : nested_template_absent kn depth t -> nested_raw_argument_using heads rec depth t
| nrp_product heads rec depth na A B : nested_template_absent kn depth A ->
 nested_raw_argument_using heads (nested_template_binder_flag declarations rec A :: rec) (S depth) B -> nested_raw_argument_using heads rec depth (Ast.tProd na A B)
| nrp_let heads rec depth na b A B : nested_raw_argument_using heads rec depth (TemplateSyntaxSharing.shared_subst0 [b] B) ->
 nested_raw_argument_using heads rec depth (Ast.tLetIn na b A B)
| nrp_head heads rec depth t ind u args : AstUtils.decompose_app t = (Ast.tInd ind u,args) ->
 In (ind,u) heads -> forallb (nested_template_absent kn depth) args -> nested_raw_argument_using heads rec depth t
| nrp_recursive heads rec depth t args ind u : AstUtils.decompose_app t = (Ast.tInd ind u,args) ->
 direct_positive_occurrence kn instance arities t -> forallb (nested_template_absent kn depth) args ->
 nested_raw_argument_using heads rec depth t
| nrp_reduction heads rec depth t next : nested_template_reduct declarations t = Some next ->
 nested_raw_argument_using heads rec depth next -> nested_raw_argument_using heads rec depth t
| nrp_nested heads rec depth t ind u args md body marker nrec :
 AstUtils.decompose_app t = (Ast.tInd ind u,args) ->
 template_inductive declarations ind = Some (md,body) ->
 nested_raw_open_valid kn depth ind u args md body ->
 nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) ->
 nested_template_freshb declarations kn marker heads args
   (map (nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 In nrec (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
   (S (nested_template_uniform_bound md) - nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))) ->
 All (fun source => ∑ abstracted,
   abstraction ind (mkInd marker 0) md nrec source abstracted *
   nested_raw_constructor_using ((mkInd marker 0,u)::heads)
     (nested_template_open_flags declarations u md nrec (firstn md.(Ast.Env.ind_npars) args) (rec))
     (md.(Ast.Env.ind_npars) - nrec + depth) (mkInd marker 0) u true
     (TemplateSyntaxSharing.shared_subst0 (List.rev (nested_template_open_arguments md nrec (firstn md.(Ast.Env.ind_npars) args)))
       (subst_instance u abstracted)))
   (map (nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 nested_raw_argument_using heads rec depth t
with nested_raw_constructor_using : list nested_template_head -> list bool -> nat -> inductive -> Instance.t -> bool -> Ast.term -> Type :=
| nrc_conclusion heads rec depth head u reduce t args :
 AstUtils.decompose_app t = (Ast.tInd head u,args) ->
 forallb (nested_template_absent kn depth) args -> nested_raw_constructor_using heads rec depth head u reduce t
| nrc_product heads rec depth head u reduce na A B : nested_raw_argument_using heads rec depth A ->
 nested_raw_constructor_using heads (nested_template_binder_flag declarations rec A :: rec) (S depth) head u reduce B ->
 nested_raw_constructor_using heads rec depth head u reduce (Ast.tProd na A B)
| nrc_let heads rec depth head u reduce na b A B :
 nested_raw_constructor_using heads rec depth head u reduce (TemplateSyntaxSharing.shared_subst0 [b] B) ->
 nested_raw_constructor_using heads rec depth head u reduce (Ast.tLetIn na b A B)
| nrc_reduction heads rec depth head u t next : nested_template_reduct declarations t = Some next ->
 nested_raw_constructor_using heads rec depth head u true next -> nested_raw_constructor_using heads rec depth head u true t.
End RawJudgments.

Lemma nested_ind_bind_return {Q R} q (pre : Q -> Prop)
 (post : forall q, R q -> Prop) (tree : orec Q R (R q)) :
 orec_ind_step q pre post (orec_bind tree o_ret) -> orec_ind_step q pre post tree.
Proof.
 induction tree as [v|P k ih|request k ih]; cbn.
 - trivial.
 - intros checked h. apply ih. apply checked.
 - intros [before after]. split; [exact before|]. intros v accepted. apply ih. now apply after.
Qed.

Lemma nested_partial_bind_inv {A B} (p : partial A) (k : A -> partial B) result :
 p_bind p k ↦ result -> exists value, p ↦ value /\ k value ↦ result.
Proof.
 destruct p as [domain compute]. intros [defined computed].
 destruct defined as [before after]. exists (compute before). split.
 - split; [exact before|]. intro other. exact (unique_value {| defined := domain; value := compute |} other before).
 - split; [exact after|]. intro other.
   specialize (computed (ex_intro _ before after)). cbn in computed.
   rewrite <- computed. apply unique_value.
Qed.

(** * TemplateNestedPositivityFieldReadback *)

(** Readback and local invariants for symbolic positivity fields. Original
    abstraction uses checked source typing; closure, telescope shape and
    saturation handle the resulting fields without typing marker heads. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICCaseInstantiation PCUICGuardSpecification.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityChecker TemplateNestedPositivityReflection TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations PCUICNestedPositivitySpec PCUICNestedPositivityTransport.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Lemma nested_trans_let_inv t na b A B :
 match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end -> trans t=Ast.tLetIn na b A B ->
 ∑ sa value domain body cache, (t=tLetIn na sa value domain body cache) *
   (trans value=b) * (trans domain=A) * (trans body=B).
Proof.
 destruct t; cbn[trans]; intros root; try discriminate; try contradiction.
 - intros [= names values domains bodies]. subst. repeat eexists; reflexivity.
 - cbn[Ast.mkApps]. destruct(trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.
Lemma nested_telescope_conclusion_readback head t ind u args :
 nested_constructor_telescope head t ->
 AstUtils.decompose_app(trans t)=(Ast.tInd ind u,args) ->
 ∑ actual, (t=tInd ind u actual) * (map trans actual=args).
Proof.
 intros shape erased. destruct shape; cbn[trans] in erased;
  try discriminate erased.
 rw (AstUtils.decompose_app_mkApps (Ast.tInd head u0) (map trans args0) eq_refl) in erased.
 injection erased as <- <- <-. exists args0; split; reflexivity.
Qed.
Lemma nested_field_absent kn Γ t : closedn #|Γ| t -> template_no_ind_occ kn (trans t) -> no_block_occ kn Γ t.
Proof. intros closed absent. unfold no_block_occ. apply andb_and; split; [exact closed|now rw no_ind_occ_trans in absent]. Qed.
Lemma nested_field_arguments_absent kn Γ args : forallb (closedn #|Γ|) args ->
 forallb (nested_template_absent kn #|Γ|) (map trans args) -> All(fun occurrence_term => Box(no_block_occ kn Γ occurrence_term)) args.
Proof.
 intros closed absent. apply forallb_All in closed, absent.
 apply All_map_inv in absent. pose proof(All_mix closed absent) as combined.
 eapply All_impl; [exact combined|]. intros t [ct nt]. unfold nested_template_absent in nt.
 apply andb_and in nt as [_ nt]. constructor. now apply nested_field_absent.
Qed.
Section Source.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (declarations:Ast.Env.global_declarations)
 (view:template_environment_view Σ declarations).
Lemma nested_declared_signature_count signature (models:nested_signature_models Σ signature)
 ind container body (declared:declared_inductive Σ ind container body) :
 signature ind None=Some(ind_realargs body).
Proof.
 pose proof(models.1 ind container body Instance.empty declared) as count.
 unfold ind_telescope,app_context in count.
 rw context_assumptions_rev !context_assumptions_subst_instance context_assumptions_app in count.
 rw (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared).
 rw Nat.add_comm. exact count.
Qed.
Lemma nested_surface_core_closed k t : closedn k t -> closedn k (source_surface_core t).
Proof. induction t; cbn; auto. intro h. apply andb_and in h as [_ h]. auto. Qed.
Lemma nested_surface_core_saturated signature t :
 nested_head_saturated signature t -> nested_head_saturated signature (source_surface_core t).
Proof. induction t; cbn; auto. Qed.
Lemma nested_positive_argument_core kn md heads Γ t :
 nested_positive_argument Σ kn md heads Γ (source_surface_core t) -> nested_positive_argument Σ kn md heads Γ t.
Proof. induction t; cbn; auto; intro h; first [apply npa_up|apply npa_upA]; auto. Qed.
Lemma comparison_positive_argument_core kn md heads Γ t :
 comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ (source_surface_core t) -> comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ t.
Proof. induction t; cbn; auto; intro h; first [apply cpa_up|apply cpa_upA]; auto. Qed.
(** A positive end of a chain of root peels and steps makes its source
    positive: a peel is read through by [cpa_up], a step by [cpa_reduction]. *)
Lemma positivity_peel_comparison_argument kn md heads Γ t u :
 positivity_peel_reduction Σ Γ t u ->
 comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ u ->
 comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ t.
Proof.
 induction 1 as [x|s0 s1 A v chain ih|x y v first chain ih]; intro positive.
 - exact positive.
 - apply cpa_up. exact(ih positive).
 - eapply cpa_reduction; [exact(pos_red_step _ _ _ _ _ first (pos_red_refl _ _ _))|exact(ih positive)].
Qed.
Lemma positivity_peel_telescope head Γ t u :
 positivity_peel_reduction Σ Γ t u -> nested_constructor_telescope head t ->
 positivity_reduction Σ Γ t u.
Proof.
 induction 1 as [x|s0 s1 A v chain ih|x y v first chain ih]; intro shape.
 - constructor.
 - inversion shape.
 - eapply pos_red_step; [exact first|]. apply ih.
   exact(nested_constructor_telescope_reduction _ _ _ _ _
     (pos_red_step _ _ _ _ _ first (pos_red_refl _ _ _)) shape).
Qed.
Lemma positivity_reduction_snoc Γ t u v :
 positivity_reduction Σ Γ t u -> positivity_step Σ Γ u v -> positivity_reduction Σ Γ t v.
Proof.
 induction 1 as [x|x y z first rest ih]; intro last.
 - exact(pos_red_step _ _ _ _ _ last (pos_red_refl _ _ _)).
 - exact(pos_red_step _ _ _ _ _ first (ih last)).
Qed.
End Source.

Lemma nested_raw_inductive_absence kn raw ind u args :
 AstUtils.decompose_app raw=(Ast.tInd ind u,args) ->
 template_no_ind_occ kn raw=(negb(eqb kn ind.(inductive_mind)) && forallb(template_no_ind_occ kn) args).
Proof.
 intro shape. destruct raw; cbn[AstUtils.decompose_app] in shape; try discriminate;
 inversion shape; subst; cbn; now rw ?andb_true_r.
Qed.
Lemma nested_active_head_closed kn Γ t ind u args :
 closedn #|Γ| t -> AstUtils.decompose_app(trans t)=(Ast.tInd ind u,args) ->
 ind.(inductive_mind)<>kn -> forallb(nested_template_absent kn #|Γ|) args -> no_block_occ kn Γ t.
Proof.
 intros closed shape different absent. apply nested_field_absent; [exact closed|].
 rw (nested_raw_inductive_absence _ _ _ _ _ shape). apply andb_and; split.
 - apply ReflectEq.neqb; congruence.
 - apply All_forallb. eapply All_impl; [now apply forallb_All|].
   intros arg ready. unfold nested_template_absent in ready. now apply andb_and in ready as [_ ready].
Qed.
Lemma nested_field_substitution_valid signature (Γ:context) na s b A body T :
 closedn #|Γ| (tLetIn na s b A body T) -> nested_head_saturated signature(tLetIn na s b A body T) ->
 closedn #|Γ| (subst10 b body) * nested_head_saturated signature(subst10 b body).
Proof.
 cbn[closedn nested_head_saturated]. intros closed saturated.
 apply andb_and in closed as [closed vt]. apply andb_and in closed as [closed vbody].
 apply andb_and in closed as [vb va].
 apply andb_and in saturated as [saturated sbody]. apply andb_and in saturated as [sb sa]. split.
 - apply closedn_subst0; cbn; [now rw vb|now rw Nat.add_1_r].
 - apply nested_head_saturated_subst; [exact sbody|cbn;now rw sb].
Qed.

(** * PCUICNestedPositivityInitialSignature *)

Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICGuardSpecification.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNestedPositivitySpec PCUICNestedPositivityTransport.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Initial.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) kn md
 (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None).
Lemma nested_arities_signature_extends :
 nested_signature_extension (nested_declared_signature Σ.1)
   (nested_declared_signature (arities_env Σ kn md).1).
Proof.
 intros ind constructor arity known.
 unfold nested_declared_signature, lookup_inductive, lookup_constructor,
   lookup_constructor_gen,lookup_inductive_gen,lookup_minductive_gen in known |- *.
 change (lookup_env (arities_env Σ kn md).1 ind.(inductive_mind)) with
   (if eqb ind.(inductive_mind) kn then Some(InductiveDecl(arities_decl md)) else lookup_env Σ ind.(inductive_mind)).
 destruct(eqb_spec ind.(inductive_mind) kn) as [same|different].
 - rw same fresh in known. destruct constructor; discriminate.
 - exact known.
Qed.
Lemma nested_arities_symbolic_signature :
 nested_symbolic_signature Σ kn md [] (nested_declared_signature (arities_env Σ kn md).1).
Proof.
 constructor.
 - eapply nested_signature_models_extension; [exact(nested_declared_signature_models wfΣ)|exact nested_arities_signature_extends].
 - intros i body chosen.
   assert(declared:declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body)).
   { split.
     - left. reflexivity.
     - cbn[arities_decl ind_bodies]. now rw nth_error_map chosen. }
   exact(nested_declared_signature_count wfAr _ (nested_declared_signature_models wfAr) _ _ _ declared).
 - intros name missing other active.
   unfold nested_declared_signature,lookup_inductive,lookup_inductive_gen,lookup_minductive_gen.
   cbn[inductive_mind inductive_ind].
   change (lookup_env (arities_env Σ kn md).1 name) with
     (if eqb name kn then Some(InductiveDecl(arities_decl md)) else lookup_env Σ name).
   destruct(eqb_spec name kn); [contradiction|]. now rw missing.
Qed.
End Initial.

(** * TemplateNestedPositivityTotal *)

Set Default Goal Selector "1".
(** Termination of recursive field inspection, separated from finite metadata
    traversal and normalization of original constructor sources. The descent
    relation uses syntax and raw abstraction witnesses, not worker graphs.
    Argument edges retain the worker's absence and active-head guards, so
    returning immediately does not create a normalization obligation. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateIndCheck TemplateDirectPositivity TemplateNestedPositivityChecker PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.

Definition nested_inspection_request q : Prop :=
 match q with nt_argument _ _ _ _ _ | nt_constructor _ _ _ _ _ _ _ _ => True | _=>False end.

Inductive nested_inspection_descent declarations kn :
 nested_template_request -> nested_template_request -> Prop :=
| nid_argument_product heads bound rec depth na A B :
 nested_template_absent kn depth (Ast.tProd na A B)=false ->
 nested_template_absent kn depth A=true ->
 nested_inspection_descent declarations kn (nt_argument heads bound (nested_template_binder_flag declarations rec A :: rec) (S depth) B)
   (nt_argument heads bound rec depth (Ast.tProd na A B))
| nid_argument_let heads bound rec depth na b A B :
 nested_template_absent kn depth (Ast.tLetIn na b A B)=false ->
 nested_inspection_descent declarations kn (nt_argument heads bound rec depth (TemplateSyntaxSharing.shared_subst0 [b] B))
   (nt_argument heads bound rec depth (Ast.tLetIn na b A B))
| nid_argument_reduction heads bound rec depth t next :
 nested_inspection_reduct declarations kn heads t=Some next ->
 nested_template_absent kn depth t=false ->
 nested_inspection_descent declarations kn (nt_argument heads bound rec depth next) (nt_argument heads bound rec depth t)
| nid_constructor_domain heads bound rec depth head u reduce na A B :
 nested_inspection_descent declarations kn (nt_argument heads bound rec depth A)
   (nt_constructor heads bound rec depth head u reduce (Ast.tProd na A B))
| nid_constructor_body heads bound rec depth head u reduce na A B :
 nested_inspection_descent declarations kn (nt_constructor heads bound (nested_template_binder_flag declarations rec A :: rec) (S depth) head u reduce B)
   (nt_constructor heads bound rec depth head u reduce (Ast.tProd na A B))
| nid_constructor_let heads bound rec depth head u reduce na b A B :
 nested_inspection_descent declarations kn
   (nt_constructor heads bound rec depth head u reduce (TemplateSyntaxSharing.shared_subst0 [b] B))
   (nt_constructor heads bound rec depth head u reduce (Ast.tLetIn na b A B))
| nid_constructor_reduction heads bound rec depth head u t next :
 nested_inspection_reduct declarations kn heads t=Some next ->
 nested_inspection_descent declarations kn (nt_constructor heads bound rec depth head u true next)
   (nt_constructor heads bound rec depth head u true t)
| nid_nested heads bound rec depth t ind u args md body marker nrec source abstracted :
 nested_template_absent kn depth t=false ->
 AstUtils.decompose_app t=(Ast.tInd ind u,args) ->
 existsb(fun h=>eqb h (ind,u)) heads=false ->
 template_inductive declarations ind=Some(md,body) ->
 nested_raw_open_valid kn depth ind u args md body ->
 nested_bound_admits bound (nested_boundary declarations ind u args) ->
 nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) ->
 nested_template_freshb declarations kn marker heads args
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 In nrec (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
   (S (nested_template_uniform_bound md)-nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))) ->
 In source (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 nested_raw_abstraction declarations ind (mkInd marker 0) (nested_template_instance md) nrec
   (firstn nrec (map Ast.tRel (List.rev(seq 0 md.(Ast.Env.ind_npars))))) source abstracted ->
 nested_inspection_descent declarations kn
   (nt_constructor ((mkInd marker 0,u)::heads) (Some (nested_boundary declarations ind u args)) rec depth (mkInd marker 0) u true
     (TemplateSyntaxSharing.shared_subst0 (List.rev(firstn md.(Ast.Env.ind_npars) args)) (subst_instance u abstracted)))
   (nt_argument heads bound rec depth t).

(** * TemplateNestedPositivityTypedRawSoundness *)

(** The typed exhaustive worker produces the shared structural inspection
    grammar, with proof-opaque typed abstraction at every opened constructor. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateIndCheck TemplateConversion TemplateDirectPositivity TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_typed_constructor_abstraction declarations constraints ind marker md nrec source abstracted :=
 nested_typed_raw_abstraction declarations(nested_typed_container_reader declarations constraints md)
   ind marker(nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))
   (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source abstracted.
Definition nested_typed_raw_argument declarations constraints kn instance arities :=
 nested_raw_argument_using declarations kn instance arities(nested_typed_constructor_abstraction declarations constraints).
Definition nested_typed_raw_constructor declarations constraints kn instance arities :=
 nested_raw_constructor_using declarations kn instance arities(nested_typed_constructor_abstraction declarations constraints).
Definition nested_typed_raw_post declarations constraints kn instance arities q : nested_template_response q -> Prop :=
 match q with
 |nt_argument heads bound rec depth t=>fun accepted=>accepted=true->squash(nested_typed_raw_argument declarations constraints kn instance arities heads rec depth t)
 |nt_constructor heads bound rec depth head u reduce t=>fun accepted=>accepted=true->squash(nested_typed_raw_constructor declarations constraints kn instance arities heads rec depth head u reduce t)
 |nt_fresh candidate heads args sources=>fun result=>nested_template_freshb declarations kn result heads args sources=true
 |_=>fun _=>True
 end.
Definition nested_typed_raw_fields declarations constraints kn instance arities heads rec depth ind marker u md nrec actual sources :=
 All(fun source=>∑ abstracted,
   nested_typed_constructor_abstraction declarations constraints ind marker md nrec source abstracted *
   nested_typed_raw_constructor declarations constraints kn instance arities((marker,u)::heads)
     (nested_template_open_flags declarations u md nrec actual rec) (md.(Ast.Env.ind_npars) - nrec + depth) marker u true
     (TemplateSyntaxSharing.shared_subst0(List.rev (nested_template_open_arguments md nrec actual))(subst_instance u abstracted)))sources.
Section Soundness.
Context(declarations:Ast.Env.global_declarations)(constraints:nested_positivity_environment)(kn:kername)(instance:Instance.t)(arities:list nat).
Let worker:=nested_typed_exhaustive_body declarations constraints kn instance arities.
Let search:=nested_typed_constructor_search declarations constraints.
Let post:=nested_typed_raw_post declarations constraints kn instance arities.
Lemma nested_typed_exhaustive_field_sound heads bound rec depth ind marker u md nrec actual source q
 (k:bool->orec nested_template_request nested_template_response(nested_template_response q)) :
 orec_ind_step q(fun _=>True)post(k false) ->
 (forall abstracted,
   nested_typed_constructor_abstraction declarations constraints ind marker md nrec source abstracted ->
   nested_typed_raw_constructor declarations constraints kn instance arities((marker,u)::heads) rec depth marker u true
     (Ast.subst0(List.rev actual)(subst_instance u abstracted)) ->
   orec_ind_step q(fun _=>True)post(k true)) ->
 orec_ind_step q(fun _=>True)post
   (orec_bind(search ind marker md nrec
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source
     (fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
       (Ast.subst0(List.rev actual)(subst_instance u abstracted)))o_ret))k).
Proof.
 intros failed accepted.
 set(formal:=firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars))))).
 set(check:=fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
       (Ast.subst0(List.rev actual)(subst_instance u abstracted)))o_ret).
 assert(search0:forall candidates,
 All(nested_typed_constructor_abstraction declarations constraints ind marker md nrec source)candidates ->
 orec_ind_step q(fun _=>True)post(orec_bind(nested_candidate_search check candidates)k)).
 { intros candidates ready. induction ready as [|output outputs abstracted ready ih].
   - exact failed.
   - cbn[nested_candidate_search]. apply nested_ind_bind_assoc.
     cbn[check nested_template_call orec_bind orec_ind_step post nested_typed_raw_post].
     split;[exact I|]. intros result checked.
     destruct result; [|exact ih]. destruct(checked eq_refl)as[positive].
     exact(accepted output abstracted positive). }
 assert(fallback:orec_ind_step q(fun _=>True)post
   (orec_bind(orec_bind(o_lift(nested_typed_candidates declarations
     (nested_typed_container_reader declarations constraints md)ind marker(nested_template_instance md)nrec
     (nested_typed_parameter_context md.(Ast.Env.ind_params))formal source))
     (nested_candidate_search check))k)).
 { apply nested_ind_bind_assoc. apply nested_candidate_lift_ind. intros results execution.
   destruct(nested_typed_candidates_sound declarations(nested_typed_container_reader declarations constraints md)
     ind marker(nested_template_instance md)nrec _ formal source _ execution)as[checked].
   exact(search0 _ checked). }
 unfold search. rw nested_typed_constructor_search_unfold. unfold nested_typed_candidate_preferred.
 fold formal check. apply nested_ind_bind_assoc.
 apply nested_candidate_lift_ind. intros[output|]chosen;[|exact fallback].
 destruct(nested_typed_abstraction_sound declarations(nested_typed_container_reader declarations constraints md)
   ind marker(nested_template_instance md)nrec _ formal source output chosen)as[abstracted].
 apply nested_ind_bind_assoc.
 cbn[check nested_template_call orec_bind orec_ind_step post nested_typed_raw_post].
 split;[exact I|]. intros result checked. destruct result; [|exact fallback].
 destruct(checked eq_refl)as[positive]. exact(accepted output abstracted positive).
Qed.
Lemma nested_typed_exhaustive_constructors_sound heads bound rec depth ind marker u md nrec actual sources q
 (k:bool->orec nested_template_request nested_template_response(nested_template_response q)) :
 orec_ind_step q(fun _=>True)post(k false) ->
 (nested_typed_raw_fields declarations constraints kn instance arities heads rec depth ind marker u md nrec actual sources ->
   orec_ind_step q(fun _=>True)post(k true)) ->
 orec_ind_step q(fun _=>True)post
   (orec_bind(nested_exhaustive_constructors_with declarations search heads bound rec depth ind marker u md nrec actual sources)k).
Proof.
 revert k. induction sources as [|source sources ih]; intros k failed accepted;
 cbn[nested_exhaustive_constructors_with orec_bind].
 - apply accepted. constructor.
 - apply nested_ind_bind_assoc. apply nested_typed_exhaustive_field_sound;[exact failed|].
   intros output abstracted positive. apply ih;[exact failed|]. intros rest.
   apply accepted. constructor;[exists output;now split|exact rest].
Qed.
Lemma nested_typed_exhaustive_prefixes_sound heads bound rec depth ind marker u md actual sources candidates q
 (k : bool -> orec nested_template_request nested_template_response (nested_template_response q)) :
 orec_ind_step q (fun _ => True) post (k false) ->
 (forall nrec, In nrec candidates -> nested_typed_raw_fields declarations constraints kn instance arities heads rec depth ind marker u md nrec actual sources ->
   orec_ind_step q (fun _ => True) post (k true)) ->
 orec_ind_step q (fun _ => True) post
   (orec_bind (nested_exhaustive_prefixes_with declarations search heads bound rec depth ind marker u md actual sources candidates) k).
Proof.
 revert k. induction candidates as [|nrec candidates ih]; intros k failed accepted;
 cbn [nested_exhaustive_prefixes_with orec_bind].
 - exact failed.
 - apply nested_ind_bind_assoc. apply nested_typed_exhaustive_constructors_sound.
   + apply ih; [exact failed|]. intros n member fields. apply (accepted n); [now right|exact fields].
   + intros fields. apply (accepted nrec); [now left|exact fields].
Qed.
Lemma nested_typed_exhaustive_open_sound heads bound rec depth t ind u args
 (shape : AstUtils.decompose_app t = (Ast.tInd ind u,args)) :
 orec_ind_step (nt_argument heads bound rec depth t) (fun _ => True) post
   (nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args).
Proof.
 unfold nested_exhaustive_open_with.
 destruct (template_inductive declarations ind) as [[md body]|] eqn:found;
 [|cbn [orec_ind_step post nested_typed_raw_post]; intro impossible; discriminate].
 fold (nested_raw_open_valid kn depth ind u args md body).
 destruct (nested_raw_open_valid kn depth ind u args md body) eqn:valid;
 [|cbn [orec_ind_step post nested_typed_raw_post]; intro impossible; discriminate].
 destruct (nested_bound_admits bound (nested_boundary declarations ind u args)) eqn:admits;
 [|cbn [orec_ind_step post nested_typed_raw_post]; intro impossible; discriminate].
 destruct (nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args)) eqn:captures;
 [|cbn [orec_ind_step post nested_typed_raw_post]; intro impossible; discriminate].
 cbn [nested_template_call orec_ind_step post nested_typed_raw_post]. split; [exact I|].
 intros marker fresh. apply nested_ind_bind_return. apply nested_typed_exhaustive_prefixes_sound.
 - cbn [orec_ind_step post nested_typed_raw_post]. intro impossible. discriminate.
 - intros nrec candidate fields. cbn [orec_ind_step post nested_typed_raw_post]. intros _. apply sq.
   eapply nrp_nested; eassumption.
Qed.

Lemma nested_typed_exhaustive_worker_sound : funind worker (fun _ => True) post.
Proof.
 intros q _. destruct q.
 - unfold worker, nested_typed_exhaustive_body, nested_exhaustive_argument_body_with.
 fold search.
   destruct (nested_template_absent kn depth t) eqn:absent.
   + cbn [orec_ind_step post nested_typed_raw_post]. intros _. apply sq. now apply nrp_closed.
   + assert (reduce : orec_ind_step (nt_argument heads bound rec depth t) (fun _ => True) post
       (match nested_inspection_reduct declarations kn heads t with
        | Some next => nested_template_call (nt_argument heads bound rec depth next) o_ret
        | None => o_ret false end)).
     { destruct (nested_inspection_reduct declarations kn heads t) as [next|] eqn:step; [pose proof (nested_inspection_reduct_selected _ _ _ _ _ step)|];
       cbn [nested_template_call orec_ind_step post nested_typed_raw_post].
       - split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [proof].
         apply sq. eapply nrp_reduction; eassumption.
       - intro impossible. discriminate. }
     assert (fallback : orec_ind_step (nt_argument heads bound rec depth t) (fun _ => True) post
       (let '(head,args) := AstUtils.decompose_app t in
        match head with
        | Ast.tInd ind u =>
          if existsb (fun h => eqb h (ind,u)) heads then o_ret (forallb (nested_template_absent kn depth) args)
          else if eqb ind.(inductive_mind) kn then o_ret (direct_positive_occurrence kn instance arities t &&
            forallb (nested_template_absent kn depth) args)
          else nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args
        | _ => match nested_inspection_reduct declarations kn heads t with
          | Some next => nested_template_call (nt_argument heads bound rec depth next) o_ret
          | None => o_ret false end end)).
     { destruct (AstUtils.decompose_app t) as [head args] eqn:shape.
       destruct head; try exact reduce.
       destruct (existsb (fun h => eqb h (ind,u)) heads) eqn:member.
       - cbn [orec_ind_step post nested_typed_raw_post]. intros free. apply sq. eapply nrp_head; [exact shape| |exact free].
         apply existsb_exists in member as [h [present same]]. apply eqb_eq in same. now subst h.
       - destruct (eqb ind.(inductive_mind) kn).
         + cbn [orec_ind_step post nested_typed_raw_post]. intros accepted.
           apply andb_and in accepted as [recursive free]. apply sq. eapply nrp_recursive; eassumption.
         + now apply nested_typed_exhaustive_open_sound. }
     destruct t; try exact fallback.
     * destruct (nested_template_absent kn depth t1) eqn:domain;
         cbn [nested_template_call orec_ind_step post nested_typed_raw_post]; [|intro impossible; discriminate].
       split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [positive].
       apply sq. now apply nrp_product.
 - unfold worker, nested_typed_exhaustive_body, nested_template_constructor_body.
   assert (reduct : orec_ind_step (nt_constructor heads bound rec depth head u reduce t) (fun _ => True) post
    (if reduce then match nested_inspection_reduct declarations kn heads t with
      | Some next => nested_template_call (nt_constructor heads bound rec depth head u reduce next) o_ret
      | None => o_ret false end else o_ret false)).
   { destruct reduce; [|cbn [orec_ind_step post nested_typed_raw_post]; intro impossible; discriminate].
     destruct (nested_inspection_reduct declarations kn heads t) as [next|] eqn:step; [pose proof (nested_inspection_reduct_selected _ _ _ _ _ step)|];
       cbn [nested_template_call orec_ind_step post nested_typed_raw_post]; [|intro impossible; discriminate].
     split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [positive].
     apply sq. eapply nrc_reduction; eassumption. }
   assert (fallback : orec_ind_step (nt_constructor heads bound rec depth head u reduce t) (fun _ => True) post
     (let '(h,args) := AstUtils.decompose_app t in
      if match h with Ast.tInd i v => eqb i head && eqb v u &&
          forallb (nested_template_absent kn depth) args | _ => false end
      then o_ret true else if reduce then match nested_inspection_reduct declarations kn heads t with
        | Some next => nested_template_call (nt_constructor heads bound rec depth head u reduce next) o_ret
        | None => o_ret false end else o_ret false)).
   { destruct (AstUtils.decompose_app t) as [h args] eqn:shape. destruct h; try exact reduct.
     destruct (eqb ind head && eqb u0 u && forallb (nested_template_absent kn depth) args) eqn:checks;
       [|exact reduct].
     apply andb_and in checks as [both free]. apply andb_and in both as [same instance_same].
     apply eqb_eq in same. apply eqb_eq in instance_same. subst ind u0.
     cbn [orec_ind_step post nested_typed_raw_post]. intros _. apply sq. eapply nrc_conclusion; eassumption. }
   destruct t; try exact fallback.
   + cbn [nested_template_call orec_ind_step post nested_typed_raw_post]. split; [exact I|].
     intros [|] checked; [|intro impossible; discriminate]. destruct (checked eq_refl) as [domain].
     split; [exact I|]. intros result checked_body accepted. destruct (checked_body accepted) as [body].
     apply sq. now apply nrc_product.
   + cbn [nested_template_call orec_ind_step post nested_typed_raw_post]. split; [exact I|].
     intros result checked accepted. destruct (checked accepted) as [body]. apply sq. now apply nrc_let.
 - exact I.
 - exact I.
 - unfold worker,nested_typed_exhaustive_body.
   unfold nested_template_fresh_body. cbn.
   destruct(nested_template_freshb declarations kn candidate heads args sources)eqn:fresh;
     cbn[orec_ind_step post nested_typed_raw_post].
   + exact fresh.
   + split;[exact I|]. intros result good. exact good.
Qed.

Theorem nested_typed_exhaustive_argument_raw_sound heads bound rec depth t :
 graph worker (nt_argument heads bound rec depth t) true ->
 squash (nested_typed_raw_argument declarations constraints kn instance arities heads rec depth t).
Proof.
 intro execution.
 exact (funind_graph worker (fun _ => True) post (nt_argument heads bound rec depth t) true nested_typed_exhaustive_worker_sound I execution eq_refl).
Qed.
Theorem nested_typed_exhaustive_constructor_raw_sound heads bound rec depth head u reduce t :
 graph worker (nt_constructor heads bound rec depth head u reduce t) true ->
 squash (nested_typed_raw_constructor declarations constraints kn instance arities heads rec depth head u reduce t).
Proof.
 intro execution.
 exact (funind_graph worker (fun _ => True) post (nt_constructor heads bound rec depth head u reduce t) true nested_typed_exhaustive_worker_sound I execution eq_refl).
Qed.
End Soundness.

Theorem nested_typed_constructors_raw_sound declarations constraints kn md arities i constructors :
 nested_typed_exhaustive_check_constructors declarations constraints kn md arities i constructors ↦ true ->
 squash (All (fun cd => nested_typed_raw_constructor declarations constraints kn (nested_template_instance md) arities [] [] 0
   (mkInd kn i) (nested_template_instance md) false
   (name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0 (nested_template_instance md) cd.(Ast.Env.cstr_type))) constructors).
Proof.
 induction constructors as [|cd constructors ih]; intro execution.
 - apply sq. constructor.
 - apply nested_partial_bind_inv in execution as [[|] [first rest]].
   + destruct (ih rest) as [tail].
     apply (proj2 (computational_pfix_graph_iff _ _ _)) in first.
     destruct (nested_typed_exhaustive_constructor_raw_sound _ _ _ _ _ _ _ _ _ _ _ _ _ first) as [head].
     apply sq. now constructor.
   + destruct rest as [defined impossible]. discriminate (impossible defined).
Qed.

Definition nested_typed_raw_body declarations constraints kn md arities i (body : Ast.Env.one_inductive_body) :=
 All (fun cd => nested_typed_raw_constructor declarations constraints kn (nested_template_instance md) arities [] [] 0
   (mkInd kn i) (nested_template_instance md) false
   (name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0 (nested_template_instance md) cd.(Ast.Env.cstr_type)))
 body.(Ast.Env.ind_ctors).

Theorem nested_typed_bodies_raw_sound declarations constraints kn md arities i bodies :
 nested_typed_exhaustive_check_bodies declarations constraints kn md arities i bodies ↦ true ->
 squash (Alli (nested_typed_raw_body declarations constraints kn md arities) i bodies).
Proof.
 induction bodies as [|body bodies ih] in i |- *; intro execution.
 - apply sq. constructor.
 - apply nested_partial_bind_inv in execution as [[|] [first rest]].
   + destruct (ih (S i) rest) as [tail].
     destruct (nested_typed_constructors_raw_sound _ _ _ _ _ _ _ first) as [head].
     apply sq. now constructor.
   + destruct rest as [defined impossible]. discriminate (impossible defined).
Qed.

Definition nested_typed_raw_block declarations constraints kn md :=
 Alli (nested_typed_raw_body declarations constraints kn md
   (map (fun body => (md.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices))%nat)
     md.(Ast.Env.ind_bodies))) 0 md.(Ast.Env.ind_bodies).

Theorem template_nested_typed_positive_block_raw_sound declarations constraints kn md :
 template_nested_typed_positive_block declarations constraints kn md ↦ true ->
 squash (nested_typed_raw_block declarations constraints kn md).
Proof. apply nested_typed_bodies_raw_sound. Qed.

(** * TemplateNestedPositivityOrdinaryCompleteness *)

Set Default Goal Selector "1".
(** The nested worker preserves acceptance of ordinary positive constructors. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedSpine.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityChecker TemplateNestedPositivityReflection TemplateDirectPositivity TemplateDirectInductive TemplateDirectConstructorCheck TemplateBlockReadback TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel PCUICNestedPositivitySpec PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Lemma nested_raw_closed_mkApps depth f args :
 Ast.closedn depth (Ast.mkApps f args)=Ast.closedn depth f && forallb (Ast.closedn depth) args.
Proof.
 destruct args as [|a args]; [cbn; now rw Bool.andb_true_r|].
 destruct f; cbn; try reflexivity. rw forallb_app. now rw Bool.andb_assoc.
Qed.

Lemma nested_trans_closed t : forall depth, closedn depth t -> Ast.closedn depth (trans t).
Proof.
 induction t using term_forall_list_ind; intros depth closed;
 cbn[trans closedn Ast.closedn] in *;
 try rw nested_raw_closed_mkApps;
 cbn[Ast.closedn] in *;
 unfold test_def,TemplateBasicAst.test_def in *;
 autorewrite with map in *;
 repeat (rtoProp; cbn in *; solve_all); try easy.
 - unfold test_predicate_k in H. unfold Ast.test_predicate; cbn.
   autorewrite with map. repeat(rtoProp; cbn in *; solve_all); auto.
 - unfold test_branch_k in *. repeat(rtoProp; cbn in *; solve_all); auto.
 - destruct p as [tag value]. destruct value; cbn in *;
   autorewrite with map in *; repeat(rtoProp; cbn in *; solve_all); auto.
Qed.

Lemma nested_absent_trans kn Γ t (absent:no_block_occ kn Γ t) :
 nested_template_absent kn #|Γ| (trans t)=true.
Proof.
 unfold no_block_occ in absent. apply andb_and in absent as [closed free].
 unfold nested_template_absent. rw no_ind_occ_trans free Bool.andb_true_r.
 now apply nested_trans_closed.
Qed.

Lemma nested_inductive_reduct_none declarations t ind u args
 (shape:AstUtils.decompose_app t=(Ast.tInd ind u,args)) :
 direct_positivity_reduct declarations t=None.
Proof.
 destruct t; cbn[AstUtils.decompose_app] in shape; try discriminate.
 all: inversion shape; subst; reflexivity.
Qed.

Section Completeness.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 {declarations:Ast.Env.global_declarations} (view:template_environment_view Σ declarations)
 (kn:kername) (md:mutual_inductive_body).

Lemma nested_free_arguments Γ args (free:All(fun occurrence_term => Box(no_block_occ kn Γ occurrence_term)) args) :
 forallb(nested_template_absent kn #|Γ|)(map trans args)=true.
Proof.
 induction free as [|a args [free] rest ih]; [reflexivity|].
 cbn. rw (nested_absent_trans _ _ _ free) ih. reflexivity.
Qed.

End Completeness.

(** * TemplateNestedPositivityTypedReflection *)

Import PCUICPrimitiveFree PCUICWfUniverses.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** Typed readers reflect the preferred abstraction and fallback search into
    annotated PCUIC judgments, with restoration preserving typing/conversion.
    Well-typed SProp proofs take the opaque branch under the existing kernel
    contract. No proof-head accessibility premise is used. Reflection targets
    the comparison abstraction used by production constructor positivity. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectInductiveCorrectness TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel TemplateNestedPositivityTypedChecker PartialFixpoint TemplateNestedPositivityReflection PCUICNestedPositivityAbstraction TemplateDirectPositivity PCUICNestedPositivitySpec.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionAgreements.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(hInj:DeepTypeCtorInjStatement Σ)(hNorm:TypingCertificates.DeepNormalizationIn Σ)
 (hComparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Let run:=@nested_backend_reader declarations(template_universes Σ) (template_completed_backend declarations (template_universes Σ)).
Lemma nested_sprop_same (r s:sort) (same:Sort.is_sprop r=Sort.is_sprop s): r=sSProp <-> s=sSProp.
Proof. destruct r,s;cbn in *;split;intro e;first[reflexivity|discriminate]. Qed.
(** Note 72: a raise keeps the proof status of its ends. *)
Lemma nested_raise_sprop Γ X T (raised:PCUICArityRaise.Raise Σ Γ X T):
 forall s s':sort,typing Σ Γ X(tSort s)->typing Σ Γ T(tSort s')->Sort.is_sprop s=Sort.is_sprop s'.
Proof.
 induction raised as[Γ X T c|Γ X T a b c c' w l|Γ X T na sD sX D X' na' sD' sA D' A' c cd c' r IH];
   intros s s' hX hT.
 - exact(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj c hX hT)).
 - destruct(PCUICArityRaise.chain_target_sorted_any wfΣ c s hX)as[s1 h1].
   destruct(PCUICArityRaise.chain_target_sorted_any wfΣ(PCUICConversionChain.chain_sym c')s' hT)as[s2 h2].
   rw(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj c hX h1)).
   rw -(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj c' h2 hT)).
   pose proof(PCUICConversionBoundary.conv_boundary_Sort_wf h1)as wa.
   pose proof(PCUICConversionBoundary.conv_boundary_Sort_wf h2)as wb.
   rw(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICFixArgumentRelevance.sort_relevance_unique wfΣ hInj hNorm h1(type_Sort _ _ _(typing_wf_local h1)wa))).
   rw(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICFixArgumentRelevance.sort_relevance_unique wfΣ hInj hNorm h2(type_Sort _ _ _(typing_wf_local h2)wb))).
   now destruct a,b.
 - destruct(PCUICArityRaise.chain_target_sorted_any wfΣ c s hX)as[p hP].
   destruct(PCUICArityRaise.chain_target_sorted_any wfΣ(PCUICConversionChain.chain_sym c')s' hT)as[q hQ].
   rw(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj c hX hP)).
   rw -(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj c' hQ hT)).
   rw(TemplateConversionAgreements.TemplateConversionPositive.template_product_relevance wfΣ hInj hNorm hP)(TemplateConversionAgreements.TemplateConversionPositive.template_product_relevance wfΣ hInj hNorm hQ).
   pose proof(inversion_Prod_codom hQ)as codA.
   pose proof(typing_wf_local codA)as hw.
   pose proof(weakening Σ Γ [vass na' sD' D'] _ _ wfΣ hw hP)as hl. cbn[lift] in hl.
   pose proof(inversion_Prod_codom hl)as codl.
   pose proof(PCUICNormalSound.chain_weakening_0 wfΣ(Γ':=[vass na' sD' D'])hw cd)as cdl.
   pose proof(PCUICChainCollapse.chain_retype wfΣ cdl(type_Rel Σ _ 0(vass na' sD' D')hw eq_refl))as rel0.
   pose proof(PCUICSubstitution.substitution0 codl rel0)as codX.
   rewrite PCUICArityRaise.rel0_lift_subst in codX. cbn in codX.
   exact(IH _ _ codX codA).
Qed.
Lemma nested_source_sort_total Γ t T(typed:typing Σ Γ t T):
 ∥∑ A s r,typing Σ Γ t A * typing Σ Γ A(tSort s) *
 (nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some r) * (Sort.is_sprop r=Sort.is_sprop s)∥.
Proof.
 destruct(template_split_reader_total wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated _ _ _ typed)
   as[t'[X[[[_ inferred]raised]read]]].
 destruct(annotated_typing_boundary(wfΣ:=wfΣ)inferred)as[k sortedX].
 destruct(template_split_sort_total wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated sortedX)
   as[X'[r[[[_ sortedX']below]readX]]].
 destruct(annotated_typing_boundary(wfΣ:=wfΣ)typed)as[s sortedT].
 apply sq. exists T,s,r. split;[split;[split;assumption|]|].
 - unfold nested_source_sort_with. eapply hasdef_bind.
   + exact(template_split_graph_value _ _ _ _ read).
   + exact(template_split_graph_value _ _ _ _ readX).
 - rw -(nested_raise_sprop _ _ _ raised _ _ sortedX sortedT).
   exact(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(leq_relevance_eq below)).
Qed.
Lemma nested_source_sort_reflect Γ t T s(typed:typing Σ Γ t T)
 (classified:nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some s):
 ∥∑ A s',typing Σ Γ t A * typing Σ Γ A(tSort s') * (Sort.is_sprop s=Sort.is_sprop s')∥.
Proof.
 destruct(nested_source_sort_total Γ t T typed)as[[A[s'[r[[[inferred sorted]execution]same]]]]].
 pose proof(nested_partial_result_unique _ _ _ execution classified)as e.
 injection e as e. subst r. apply sq. exists A,s'. split;[split|];assumption.
Qed.
Lemma nested_source_nonproof_reflect Γ t T s(typed:typing Σ Γ t T)
 (classified:nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some s)(nonproof:s<>sSProp):
 ∥nested_typed_nonproof Σ Γ t∥.
Proof.
 destruct(nested_source_sort_reflect Γ t T s typed classified)as[[A[s'[[inferred sorted]same]]]].
 apply sq. exists A,s'. split;[split;assumption|].
 intro e. apply nonproof. exact(proj2(nested_sprop_same _ _ same) e).
Qed.
Lemma nested_source_proof_classified Γ t P(typed:typing Σ Γ t P)
 (sorted:typing Σ Γ P(tSort sSProp)):
 nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some sSProp.
Proof.
 destruct(nested_source_sort_total Γ t P typed)as[[A[s0[s[[[inferred sortedA]computed]agree]]]]].
 assert(same:s=sSProp).
 { destruct(eqb_specT s sSProp)as[same|different];[exact same|].
   assert(witness:nested_typed_nonproof Σ Γ t).
   { exists A,s0. split;[split;assumption|]. intro e. exact(different(proj2(nested_sprop_same _ _ agree) e)). }
   exfalso. exact(nested_typed_nonproof_excludes_proof wfΣ hInj hNorm Γ t P witness typed sorted). }
 now subst s.
Qed.
Lemma nested_typed_uniform_reflect Γ args parameters
 (typing_uniform:nested_uniform_typed Σ Γ args parameters)
 (execution:nested_typed_uniform_with run(trans_local Γ)(map trans args)(map trans parameters) ↦ Some true):
 ∥nested_typed_uniform_parameters Σ Γ args parameters∥.
Proof.
 destruct(nested_typed_uniform_total wfΣ
   (completed_direct_conversion_contract wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison declarations translated)
   Γ args parameters typing_uniform)as[answer[computed correct]].
 pose proof(nested_partial_result_unique _ _ _ computed execution)as same.
 injection same as same. subst answer. destruct(proj1 correct eq_refl)as[converted].
 apply sq. eapply All2_impl;[exact converted|]. intros a b[A[typed same]]. exists A. exact same.
Qed.
Lemma nested_typed_parameters_weaken Γ na s A parameters
 (local:wf_local Σ(vass na s A::Γ))
 (typed:All(fun t=>∑ T,typing Σ Γ t T)parameters):
 All(fun t=>∑ T,typing Σ(vass na s A::Γ)t T)(map(lift 1 0)parameters).
Proof.
 apply All_map. eapply All_impl;[exact typed|]. intros t[T checked].
 exists(lift0 1 T). exact(weakening Σ Γ [vass na s A] t T wfΣ local checked).
Qed.

Lemma nested_formal_variables_typed Γ variables(local:wf_local Σ Γ)
 (bounded:forall index,In index variables->index<#|Γ|):
 All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables).
Proof.
 induction variables as[|index variables ih];cbn;[constructor|]. constructor.
 - destruct(nth_error Γ index)as[decl|]eqn:lookup.
   + eexists. eapply type_Rel;[exact local|exact lookup].
   + apply nth_error_None in lookup. pose proof(bounded index(or_introl eq_refl)). lia.
 - apply ih. intros i member. apply bounded. now right.
Qed.
Lemma nested_formal_prefix_typed Γ count(local:wf_local Σ Γ):
 All(fun a=>∑ A,typing Σ Γ a A)(map tRel(firstn count(List.rev(seq 0 #|Γ|)))).
Proof.
 apply nested_formal_variables_typed;[exact local|]. intros i member.
 assert(whole:In i(List.rev(seq 0 #|Γ|))).
 { rw -(firstn_skipn count(List.rev(seq 0 #|Γ|))). apply in_or_app. now left. }
 pose proof((proj2(in_rev (seq 0 #|Γ|)i))whole)as indexed.
 apply in_seq in indexed. lia.
Qed.
(** Note 71: an occurrence of the owner and the parameter instance give
    the typing the uniformity walk needs. *)
Lemma nested_parameter_instance_uniform_typed owner u Γ nrec inputs parameters T
 (instance:nested_parameter_instance (Σ:=Σ) owner u Γ parameters)
 (typed:typing Σ Γ (tInd owner u inputs) T):
 nested_uniform_typed Σ Γ (firstn nrec inputs) parameters.
Proof.
 destruct instance as (mdecl&idecl&Ξp&Ξr&extra&decl&split&inst).
 destruct(PCUICNestedPositivityAbstraction.nested_ind_typing_inversion _ _ _ _ _ typed)as(mdecl'&idecl'&decl'&cons&targs).
 assert(same_decl:mdecl'=mdecl /\ idecl'=idecl).
 { pose proof decl as hd1. pose proof decl' as hd2.
   unshelve eapply declared_inductive_to_gen in hd1; tea.
   unshelve eapply declared_inductive_to_gen in hd2; tea.
   exact (PCUICGlobalEnv.declared_inductive_inj hd1 hd2). }
 destruct same_decl;subst mdecl' idecl'.
 pose proof(typing_wf_local typed)as base.
 specialize(inst [] base). cbn in inst. rw (map_ext _ id) in inst;[intro t;apply PCUICLiftSubst.lift0_id|]. rw map_id in inst.
 destruct(PCUICConversionBoundary.conv_boundary_ind_telescope (Σ:=Σ) (Γ:=Γ) base decl cons)as[tele _].
 assert(prefix:wf_local Σ (Γ ,,, List.rev Ξp)).
 { rw -(List.rev_involutive (ind_telescope mdecl idecl u)) split List.rev_app_distr in tele.
   rw /app_context -app_assoc in tele. exact (All_local_env_app_inv tele).1. }
 rw split -(firstn_skipn nrec inputs) in targs.
 exact(nested_uniform_typed_of_prefixes wfΣ Γ Ξp Ξr _ _ _ extra prefix targs inst).
Qed.

(** Erasure drops lifts: an abstraction of the lift core of a typed
    non-proof source abstracts the source itself, one [tanc_up] per lift. *)
Lemma nested_typed_peel_lifts owner marker u nrec parameters Γ R : forall t T,
 typing Σ Γ t T -> nested_typed_nonproof Σ Γ t ->
 (forall U, typing Σ Γ (source_surface_core t) U -> nested_typed_nonproof Σ Γ (source_surface_core t) ->
   ∥ ∑ result, typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ (source_surface_core t) result *
     (trans result = R) ∥) ->
 ∥ ∑ result, typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ t result *
   (trans result = R) ∥.
Proof.
 intro t. induction t; intros T typed nonproof core; try exact (core T typed nonproof).
 - match goal with |- ∥ ∑ _, typed_abstract_nested_constructor _ _ _ _ _ _ _ (tUp ?a ?b ?c) _ * _ ∥ =>
     rename a into u0, b into u1, c into t end.
   match goal with IH: forall T, typing _ _ t T -> _ |- _ => rename IH into IHt end.
   cbn [source_surface_core] in core.
   destruct (PCUICConversionBoundary.inversion_tUp typed) as [typedA _].
   assert (nonproofA : nested_typed_nonproof Σ Γ t).
   { exists (tSort u0), (Sort.super u0). split; [split; [exact typedA|]|].
     - apply type_Sort; [exact (typing_wf_local typedA)|exact (typing_wf_sort wfΣ typedA)].
     - destruct u0; cbn; discriminate. }
   destruct (IHt _ typedA nonproofA core) as [[result [abstracted erased]]].
   apply sq. exists (tUp u0 u1 result). split; [now apply tanc_up|exact erased].
 - (* An arity lift is peeled the same way, by [tanc_upA]
      (TO_REVIEW note 108). *)
   match goal with |- ∥ ∑ _, typed_abstract_nested_constructor _ _ _ _ _ _ _ (tUpA ?a ?b ?c) _ * _ ∥ =>
     rename a into upT, b into ups, c into upf end.
   match goal with IH: forall T, typing _ _ upf T -> _ |- _ => rename IH into IHf end.
   cbn [source_surface_core] in core.
   destruct (upA_body_typed_nonproof wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm _ _ _ _ _ typed) as [sT body_nonproof].
   assert (nonproof_f : nested_typed_nonproof Σ Γ upf) by (exists upT, sT; exact body_nonproof).
   destruct (IHf _ (nested_typed_upA_body typed) nonproof_f core) as [[result [abstracted erased]]].
   apply sq. exists (tUpA upT ups result). split; [now apply tanc_upA|exact erased].
Qed.

Let view:=template_environment_positivity_view(template_completed_environment_view wfΣ declarations translated).
Context(owner marker:inductive)(u:Instance.t)(nrec:nat).
Theorem nested_typed_raw_abstraction_reflect : forall rawΓ parameters source output,
 nested_typed_raw_abstraction declarations run owner marker u nrec rawΓ parameters source output ->
 forall variables, parameters = map Ast.tRel variables ->
 forall Γ t T, typing Σ Γ t T -> trans t = source -> rawΓ=trans_local Γ ->
 All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables) ->
 nested_parameter_instance (Σ:=Σ) owner u Γ (map tRel variables) ->
 ∥ ∑ result, typed_abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ t result *
       (trans result = output) ∥.
Proof.
 fix reflect 5. intros rawΓ parameters source output abstracted.
 destruct abstracted as
 [rawΓ parameters raw s classified absent
 |rawΓ parameters raw args s classified nonproof decomposed uniform absent
 |rawΓ parameters raw ind v args output s classified nonproof decomposed different fields
 |rawΓ parameters na A B A' B' s classified nonproof domain body
 |rawΓ parameters na A B A' B' s classified nonproof domain body
 |rawΓ parameters raw next output s classified nonproof step rest];
 intros variables formal Γ original T typed erased ctx params instance;subst rawΓ.
 - apply sq. exists original. split; [apply tanc_closed|exact erased].
   rw -no_ind_occ_trans erased. exact absent.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   rw -erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj hNorm typed decomposed)
     as [inputs [shape arguments]]. subst args parameters.
   apply (nested_typed_peel_lifts _ _ _ _ _ Γ _ original T typed notproof).
   rw shape. clear typed notproof. intros T' typed notproof. clear T. rename T' into T.
   rw firstn_map in uniform.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert(uniform':nested_typed_uniform_with run(trans_local Γ)(map trans(firstn nrec inputs))
     (map trans(map tRel variables)) ↦ Some true).
   { rw map_map. exact uniform. }
   destruct(nested_typed_uniform_reflect Γ _ _
     (nested_parameter_instance_uniform_typed _ _ Γ nrec inputs _ T instance typed) uniform')as[conversions].
   pose proof (All_map_inv _ _ _ (forallb_All _ _ absent)) as free.
   apply sq. exists (tInd marker u (skipn nrec inputs)). split.
   + apply tanc_recursive; [exact notproof|exact conversions|].
     eapply All_impl; [exact free|]. intros t absent_t. constructor.
     rw -no_ind_occ_trans. exact absent_t.
   + cbn [trans]. rw skipn_map. reflexivity.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   rw -erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj hNorm typed decomposed)
     as [inputs [shape arguments]].
   apply (nested_typed_peel_lifts _ _ _ _ _ Γ _ original T typed notproof).
   rw shape. clear typed notproof. intros T' typed notproof. clear T. rename T' into T.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert (converted : ∥ ∑ outputs,
       All2 (typed_abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ) inputs outputs *
       (map trans outputs = output) ∥).
   { clear typed erased decomposed classified nonproof notproof shape.
     revert inputs typed_inputs arguments.
     revert args output fields. fix list_reflect 3.
     intros args output fields. destruct fields as [|a b args output first remaining].
     - intros [|t inputs] checked equal; [|discriminate].
       apply sq. exists []. split; [constructor|reflexivity].
     - intros [|t inputs] checked equal; [discriminate|].
       cbn in equal. injection equal as head tail.
       destruct (nested_all_uncons checked) as [[U typed_t] premises].
       destruct (reflect _ _ _ _ first variables formal Γ t U typed_t head eq_refl params instance)
         as [[result [abstracted_result erased_result]]].
       destruct (list_reflect _ _ remaining inputs premises tail)
         as [[results [abstracted_results erased_results]]].
       apply sq. exists (result :: results). split.
       + constructor; assumption.
       + cbn. rw erased_result. now rw erased_results. }
   destruct converted as [[outputs [abstracted_outputs erased_outputs]]].
   apply sq. exists (tInd ind v outputs). split.
   + eapply tanc_inductive; eassumption.
   + cbn [trans]. now rw erased_outputs.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A0 [B0 [[shape left] right]]]]].
   apply (nested_typed_peel_lifts _ _ _ _ _ Γ _ original T typed notproof).
   rw shape. clear typed notproof. intros T' typed notproof. clear T. rename T' into T.
   destruct (reflect _ _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv (annotated_prod_decl typed)) left eq_refl params instance) as [[A1 [abstractA erasedA]]].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rw formal. now rw nested_raw_lift_variables. }
   destruct (reflect _ _ _ _ body (map S variables) lifted _ B0 _
     (inversion_Prod_codom typed) right ltac:(change(TemplateBasicAst.mkdecl na None A::trans_local Γ=
       TemplateBasicAst.mkdecl na None(trans A0)::trans_local Γ);now rw left)
     ltac:(rw -nested_lift_variables;apply nested_typed_parameters_weaken;
       [exact(typing_wf_local(inversion_Prod_codom typed))|exact params])
     ltac:(rw -nested_lift_variables;exact(nested_parameter_instance_lift _ _ _ _ _ instance))) as [[B1 [abstractB erasedB]]].
   apply sq. exists (tProd na sa sb A1 B1). split.
   + apply tanc_product; [exact notproof|exact abstractA|]. now rw nested_lift_variables.
   + cbn [trans]. rw erasedA. now rw erasedB.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   destruct (nested_trans_lambda_inv (source_surface_core original) _ _ _ (source_surface_core_not_lift original)
       (eq_trans (template_trans_source_surface_core original) erased))
     as [sa [sb [A0 [B0 [b0 [[shape left] right]]]]]].
   apply (nested_typed_peel_lifts _ _ _ _ _ Γ _ original T typed notproof).
   rw shape. clear typed notproof. intros T' typed notproof. clear T. rename T' into T.
   destruct (nested_lambda_inputs typed) as [domain_typed body_typed].
   destruct (reflect _ _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv domain_typed) left eq_refl params instance) as [[A1 [abstractA erasedA]]].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rw formal. now rw nested_raw_lift_variables. }
   destruct (reflect _ _ _ _ body (map S variables) lifted _ b0 _ body_typed right
     ltac:(change(TemplateBasicAst.mkdecl na None A::trans_local Γ=
       TemplateBasicAst.mkdecl na None(trans A0)::trans_local Γ);now rw left)
     ltac:(rw -nested_lift_variables;apply nested_typed_parameters_weaken;
       [exact(typing_wf_local body_typed)|exact params])
     ltac:(rw -nested_lift_variables;exact(nested_parameter_instance_lift _ _ _ _ _ instance)))
     as [[b1 [abstractB erasedB]]].
   apply sq. exists (tLambda na sa sb A1 B0 b1). split.
   + apply tanc_lambda; [exact notproof|exact abstractA|]. now rw nested_lift_variables.
   + cbn [trans]. rw erasedA. now rw erasedB.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   refine (direct_positivity_reduct_real_ind wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm view Γ
     (fun x => nested_typed_nonproof Σ Γ x ->
        ∥∑ result, typed_abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ x result *
           (trans result = output)∥)
     _ _ step _ _ _ original T erased typed notproof).
   + intros s0 s1 A0 X typed_up inner notproof_up.
     destruct (inner (nested_up_body_nonproof wfΣ _ _ _ _ _ typed_up)) as [[result [abstracted result_erased]]].
     apply sq. exists (tUp s0 s1 result). split; [now apply tanc_up|exact result_erased].
   + intros x y X typed_x silent inner notproof_x.
     destruct (inner (nested_step_nonproof wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm _ _ _ silent notproof_x))
       as [[result [abstracted result_erased]]].
     apply sq. exists result. split; [|exact result_erased].
     eapply tanc_reduction; [exact notproof_x|eapply pos_red_step; [exact silent|apply pos_red_refl]|exact abstracted].
   + intros x y X typed_x real erased_y notproof_x.
     destruct (reflect _ _ _ _ rest variables formal Γ y X
       (positivity_step_typing wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm _ _ _ real _ typed_x).1
       erased_y eq_refl params instance) as [[result [abstract_result result_erased]]].
     apply sq. exists result. split; [|exact result_erased].
     eapply tanc_reduction; [exact notproof_x|eapply pos_red_step; [exact real|apply pos_red_refl]|exact abstract_result].
Qed.

Theorem nested_typed_abstraction_execution_reflect Γ t T variables output
 (typed:typing Σ Γ t T)
 (params:All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables))
 (instance:nested_parameter_instance (Σ:=Σ) owner u Γ (map tRel variables))
 (execution:nested_typed_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel variables)(trans t) ↦ Some output):
 ∥∑ result,typed_abstract_nested_constructor Σ owner marker u nrec(map tRel variables)Γ t result *
   (trans result=output)∥.
Proof.
 destruct(nested_typed_abstraction_sound declarations run owner marker u nrec _ _ _ _ execution)as[abstracted].
 exact(nested_typed_raw_abstraction_reflect _ _ _ _ abstracted variables eq_refl Γ t T typed eq_refl eq_refl params instance).
Qed.
Theorem nested_typed_abstraction_execution_common Γ t T variables output
 (typed:typing Σ Γ t T)
 (params:All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables))
 (instance:nested_parameter_instance (Σ:=Σ) owner u Γ (map tRel variables))
 (execution:nested_typed_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel variables)(trans t) ↦ Some output):
 ∥∑ result,comparison_abstract_nested_constructor(convSpec0 typing)
   Σ owner marker u nrec(map tRel variables)Γ t result * (trans result=output)∥.
Proof.
 destruct(nested_typed_abstraction_execution_reflect Γ t T variables output typed params instance execution)
   as[[result[abstracted erased]]].
 apply sq. exists result. split;[eapply nested_typed_abstraction_to_common;exact abstracted|exact erased].
Qed.
Theorem nested_typed_abstraction_execution_restored Γ t T variables output
 (typed:typing Σ Γ t T)(fresh:lookup_env Σ marker.(inductive_mind)=None)
 (params:All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables))
 (instance:nested_parameter_instance (Σ:=Σ) owner u Γ (map tRel variables))
 (execution:nested_typed_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel variables)(trans t) ↦ Some output):
 ∥∑ result,(trans result=output) *
   typing Σ Γ(nested_restore_marker marker owner(map tRel variables)result)T *
   convSpec0 typing Σ Γ  t(nested_restore_marker marker owner(map tRel variables)result)T∥.
Proof.
 destruct(nested_typed_abstraction_execution_reflect Γ t T variables output typed params instance execution)
   as[[result[abstracted erased]]].
 pose proof(nested_fresh_typed_abstraction_restoration wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison owner marker u nrec (map tRel variables) Γ t result T fresh abstracted typed)as converted.
 apply sq. exists result. split;[split;[exact erased|]|exact converted].
 exact(conv_typing wfΣ _  _ _ _ converted).2.
Qed.
Theorem nested_typed_candidate_search_reflect {Q R}(worker:forall q:Q,orec Q R(R q))
 Γ t T variables(check:Ast.term->orec Q R bool)
 (typed:typing Σ Γ t T)
 (params:All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables))
 (instance:nested_parameter_instance (Σ:=Σ) owner u Γ (map tRel variables))
 (execution:orec_returns worker(nested_typed_candidate_preferred declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel variables)(trans t)check)true):
 ∥∑ result,typed_abstract_nested_constructor Σ owner marker u nrec(map tRel variables)Γ t result *
   orec_returns worker(check(trans result))true∥.
Proof.
 destruct(nested_typed_candidate_preferred_sound worker declarations run owner marker u nrec _ _ _ check execution)
   as[[output[abstracted accepted]]].
 destruct(nested_typed_raw_abstraction_reflect _ _ _ _ abstracted variables eq_refl Γ t T typed eq_refl eq_refl params instance)
   as[[result[witness erased]]].
 apply sq. exists result. split;[exact witness|now rw erased].
Qed.
Theorem nested_typed_formal_abstraction_restored Γ t T output
 (typed:typing Σ Γ t T)(fresh:lookup_env Σ marker.(inductive_mind)=None)
 (instance:nested_parameter_instance (Σ:=Σ) owner u Γ (map tRel(firstn nrec(List.rev(seq 0 #|Γ|)))))
 (execution:nested_typed_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel(firstn nrec(List.rev(seq 0 #|Γ|))))(trans t) ↦ Some output):
 ∥∑ result,(trans result=output) *
   typing Σ Γ(nested_restore_marker marker owner(map tRel(firstn nrec(List.rev(seq 0 #|Γ|))))result)T *
   convSpec0 typing Σ Γ  t(nested_restore_marker marker owner(map tRel(firstn nrec(List.rev(seq 0 #|Γ|))))result)T∥.
Proof.
 eapply nested_typed_abstraction_execution_restored;[exact typed|exact fresh| |exact instance|exact execution].
 exact(nested_formal_prefix_typed Γ nrec(typing_wf_local typed)).
Qed.
Theorem nested_typed_proof_abstraction_total Γ t P parameters
 (typed:typing Σ Γ t P)(sorted:typing Σ Γ P(tSort sSProp)):
 nested_typed_abstraction declarations run owner marker u nrec(trans_local Γ)parameters(trans t) ↦
   (if template_no_ind_occ owner.(inductive_mind)(trans t)then Some(trans t)else None).
Proof.
 apply nested_typed_abstraction_proof_leaf.
 exact(nested_source_proof_classified Γ t P typed sorted).
Qed.
End Reflection.



Section Kernel.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(assumptions:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
(** Every well-typed SProp proof takes the opaque branch. Only inference and
    normalization of its assigned type are needed; the proof may have no
    selected-head accessibility witness. *)
Theorem nested_kernel_proof_abstraction_total owner marker u nrec Γ t P parameters
 (typed:typing Σ Γ t P)(sorted:typing Σ Γ P(tSort sSProp)):
 nested_typed_abstraction declarations(nested_completed_reader declarations(template_universes Σ))
   owner marker u nrec(trans_local Γ)parameters(trans t) ↦
   (if template_no_ind_occ owner.(inductive_mind)(trans t)then Some(trans t)else None).
Proof.
 destruct(kernel_injectivity assumptions Σ valid)as[injectivity].
 destruct(kernel_normalization assumptions Σ valid)as[normalization].
 destruct(kernel_comparison assumptions Σ valid)as[comparison].
 exact(nested_typed_proof_abstraction_total valid injectivity normalization comparison translated
   owner marker u nrec Γ t P parameters typed sorted).
Qed.
End Kernel.

(** * TemplateNestedPositivityTypedSimulation *)

Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** Typed abstraction erases to the executable grammar. Uniformity uses typed
    conversion and classification excludes reduction of proof inhabitants. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICTelescopeWf PCUICAnnotatedSpine PCUICAnnotatedCumulTyping.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonSteps PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateConversionTwoContexts TemplateDirectConversionModel TemplateDirectPositivity PCUICNestedPositivitySpec PCUICNestedPositivityAbstraction TemplateNestedPositivityTypedChecker TemplateNestedPositivityReflection.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Simulation.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(hInj:DeepTypeCtorInjStatement Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ)(hComparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Let run:=@nested_backend_reader declarations(template_universes Σ) (template_completed_backend declarations (template_universes Σ)).
Let view:=template_completed_environment_view wfΣ declarations translated.
Lemma nested_source_nonproof_classified Γ t(nonproof:nested_typed_nonproof Σ Γ t):
 ∥∑ s,(nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some s)*(s<>sSProp)∥.
Proof.
 destruct nonproof as [A[s[[typed sorted]relevant]]].
 destruct(nested_source_sort_total wfΣ hInj hNorm hComparison translated Γ t A typed)
   as[[B[s0[r[[[typedB sortedB]classified]agree]]]]].
 apply sq. exists r. split;[exact classified|]. intro same. subst r.
 assert(proof:s0=sSProp) by (destruct s0;cbn in agree;congruence). subst s0.
 eapply(nested_typed_nonproof_excludes_proof wfΣ hInj hNorm Γ t B);[|exact typedB|exact sortedB].
 exists A,s. split;[split;assumption|exact relevant].
Qed.
Lemma nested_typed_uniform_simulate Γ args parameters
 (uniform:nested_typed_uniform_parameters Σ Γ args parameters):
 nested_typed_uniform_with run(trans_local Γ)(map trans args)(map trans parameters) ↦ Some true.
Proof.
 assert(converted:nested_uniform_conversion Σ Γ args parameters).
 { eapply All2_impl;[exact uniform|]. intros a b[A same]. exists A. split;[|exact same].
   exact(conv_typing wfΣ Γ  a b A same).1. }
 destruct(nested_typed_uniform_total wfΣ
   (completed_direct_conversion_contract wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison declarations translated)
   Γ args parameters (nested_uniform_typed_of_conversions wfΣ Γ args parameters uniform))as[answer[computed correct]].
 assert(answer=true)by(apply(proj2 correct);exact(sq converted)). now subst answer.
Qed.
Lemma nested_typed_nonproof_step Γ t next(nonproof:nested_typed_nonproof Σ Γ t)
 (step:positivity_step Σ Γ t next):nested_typed_nonproof Σ Γ next.
Proof.
 destruct nonproof as[A[s[[typed sorted]relevant]]]. exists A,s. split;[split|];try assumption.
 exact(positivity_step_typing wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm Γ t next step A typed).1.
Qed.
Context(owner marker:inductive)(u:Instance.t)(nrec:nat).
Lemma nested_typed_raw_reduction parameters Γ t next output
 (nonproof:nested_typed_nonproof Σ Γ t)(reduced:positivity_reduction Σ Γ t next)
 (rest:nested_typed_raw_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map trans parameters)(trans next)output):
 ∥nested_typed_raw_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map trans parameters)(trans t)output∥.
Proof.
 induction reduced in nonproof,rest|-*;[exact(sq rest)|].
 destruct(IHreduced(nested_typed_nonproof_step _ _ _ nonproof p) rest)as[following].
 destruct(nested_source_nonproof_classified _ _ nonproof)as[[s[classified relevant]]].
 destruct nonproof as[A[r[[typed sorted]irr]]].
 pose proof(direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ p _ typed)as stepped.
 destruct(positivity_drop p).
 - apply sq. rewrite -stepped. exact following.
 - apply sq. eapply ntra_reduction;[exact classified|exact relevant|exact stepped|exact following].
Qed.
Theorem nested_typed_abstraction_trans:forall parameters Γ source output,
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall T,typing Σ Γ source T ->
 ∥nested_typed_raw_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map trans parameters)(trans source)(trans output)∥.
Proof.
 fix reflect 5. intros parameters Γ source output abstraction T typed.
 destruct abstraction as[parameters Γ t absent|
   parameters Γ args nonproof uniform absent|
   parameters Γ ind inst args outputs nonproof foreign fields|
   parameters Γ na sA sB A B A' B' nonproof domain body|
   parameters Γ na sA sB A B b A' b' nonproof domain body|
   parameters Γ t next output nonproof reduction rest|
   parameters Γ s s' A A' nonproof inner |
   parameters Γ upT ups upf upf' nonproof inner].
 - destruct(nested_source_sort_total wfΣ hInj hNorm hComparison translated Γ t T typed)
     as[[A[s0[s[[[typedA sorted]classified]agree]]]]]. apply sq. eapply ntra_closed;[exact classified|].
   now rw no_ind_occ_trans.
 - destruct(nested_source_nonproof_classified _ _ nonproof)as[[s[classified relevant]]].
   apply sq. cbn[trans]. rw -skipn_map. eapply ntra_recursive.
   + exact classified.
   + exact relevant.
   + apply AstUtils.decompose_app_mkApps. reflexivity.
   + rw firstn_map. exact(nested_typed_uniform_simulate _ _ _ uniform).
   + rw forallb_map. apply All_box_forallb. eapply All_impl;[exact absent|].
     intros a free. now rw no_ind_occ_trans.
 - assert(fields':∥All2(nested_typed_raw_abstraction declarations run owner marker u nrec
       (trans_local Γ)(map trans parameters))(map trans args)(map trans outputs)∥).
   { pose proof(nested_inductive_arguments typed)as typed_args.
     clear typed nonproof foreign. revert args outputs fields typed_args. fix traverse 3.
     intros args outputs fields typed_args. destruct fields as[|a b args outputs first rest].
     - apply sq. constructor.
     - destruct(nested_all_uncons typed_args)as[[U valid]remaining].
       destruct(reflect _ _ _ _ first _ valid)as[head].
       destruct(traverse _ _ rest remaining)as[tail]. apply sq. constructor;assumption. }
   destruct fields' as[fields'].
   destruct(nested_source_nonproof_classified _ _ nonproof)as[[s[classified relevant]]].
   apply sq. cbn[trans]. eapply ntra_inductive.
   + exact classified.
   + exact relevant.
   + apply AstUtils.decompose_app_mkApps. reflexivity.
   + exact foreign.
   + exact fields'.
 - destruct(reflect _ _ _ _ domain _ (unlift_TypUniv(annotated_prod_decl typed)))as[domain'].
   destruct(reflect _ _ _ _ body _ (inversion_Prod_codom typed))as[body'].
   destruct(nested_source_nonproof_classified _ _ nonproof)as[[s[classified relevant]]].
   apply sq. cbn[trans]. eapply ntra_product;[exact classified|exact relevant|exact domain'|].
   rw -nested_trans_lifted_parameters. exact body'.
 - destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   destruct(reflect _ _ _ _ domain _ (unlift_TypUniv domain_typed))as[domain'].
   destruct(reflect _ _ _ _ body _ body_typed)as[body'].
   destruct(nested_source_nonproof_classified _ _ nonproof)as[[s[classified relevant]]].
   apply sq. cbn[trans]. eapply ntra_lambda;[exact classified|exact relevant|exact domain'|].
   rw -nested_trans_lifted_parameters. exact body'.
 - pose proof(positivity_reduction_typing wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm _ _ _ reduction _ typed)as next_typed.
   destruct(reflect _ _ _ _ rest _ next_typed)as[following].
   exact(nested_typed_raw_reduction _ _ _ _ _ nonproof reduction following).
 - destruct(PCUICConversionBoundary.inversion_tUp typed)as[typedA _].
   cbn[trans]. exact(reflect _ _ _ _ inner _ typedA).
 - cbn[trans]. exact(reflect _ _ _ _ inner _ (nested_typed_upA_body typed)).
Qed.
End Simulation.

(** * TemplateNestedPositivityOpeningReflection *)

Set Default Goal Selector "1".
(** Reflect recursive/foreign heads and selected-marker freshness from raw
    guards and structural signatures. No typing of symbolic fields is used. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGlobalEnv.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateDirectPositivity TemplateNestedPositivityChecker PCUICNestedPositivitySpec PCUICNestedPositivityTransport TemplateNestedPositivityReflection.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionSimulations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Lemma nested_recursive_field_readback Σ kn md heads signature t ind u args
 (valid:nested_symbolic_signature Σ kn md heads signature)
 (saturated:nested_head_saturated signature t)
 (decomposed:AstUtils.decompose_app(trans t)=(Ast.tInd ind u,args))
 (accepted:direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (trans t)) :
 ∑ body actual, mdecl_at_i kn md body ind * (u=abstract_ind_instance md) *
   (source_surface_core t=tInd ind u actual) * (map trans actual=args).
Proof.
 unfold direct_positive_occurrence in accepted. rw decomposed in accepted.
 apply andb_and in accepted as [before after]. apply andb_and in before as [owner instance].
 apply eqb_eq in owner,instance. rw nth_error_map in after.
 destruct(nth_error md.(ind_bodies) ind.(inductive_ind)) as [body|] eqn:chosen; [|discriminate].
 cbn in after. apply andb_and in after as [count absent]. apply Nat.eqb_eq in count.
 assert (head:signature ind None=Some(ind_realargs body)).
 { destruct ind as [name idx]; cbn in owner,chosen |- *. subst name.
   exact(nested_symbolic_current valid idx body chosen). }
 destruct(nested_saturated_inductive_readback signature t ind u args (ind_realargs body)
   saturated head count decomposed) as [actual [same erased]].
 exists body,actual. repeat split; assumption.
Qed.
Section Foreign.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect} {Σ:global_env_ext} (wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Lemma nested_foreign_field_readback signature (models:nested_signature_models Σ signature)
 kn depth t ind u args rawmd rawbody
 (saturated:nested_head_saturated signature t)
 (decomposed:AstUtils.decompose_app(trans t)=(Ast.tInd ind u,args))
 (lookup:template_inductive declarations ind=Some(rawmd,rawbody))
 (opened:nested_raw_open_valid kn depth ind u args rawmd rawbody) :
 ∑ container body actual, declared_inductive Σ ind container body *
   (trans_minductive_body ind.(inductive_mind) container=Some rawmd) *
   (trans_one_ind_body ind.(inductive_mind) #|container.(ind_bodies)| #|container.(ind_params)|
     (abstract_ind_instance container) body=Some rawbody) *
   (source_surface_core t=tInd ind u actual) * (map trans actual=args).
Proof.
 destruct(nested_inductive_lookup_reflect translated _ _ _ lookup) as [container [body [[declared block] erased]]].
 destruct(nested_translated_block_data _ _ _ block) as [_ [_ npars]].
 unfold nested_raw_open_valid in opened. cbn zeta in opened.
 apply andb_and in opened as [opened closed]. apply andb_and in opened as [opened absent].
 apply andb_and in opened as [opened independent]. apply andb_and in opened as [opened count].
 apply Nat.eqb_eq in count.
 rw npars (template_translated_indices _ _ _ _ _ _ erased) trans_context_assumptions in count.
 assert(size:#|args|=ind_realargs body).
 { rw(nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared)
     -(declared_minductive_ind_npars (wfΣ:=wfΣ) (proj1 declared)). exact count. }
 assert(head:signature ind None=Some(ind_realargs body)).
 { exact(nested_declared_signature_count wfΣ signature models ind container body declared). }
 destruct(nested_saturated_inductive_readback signature t ind u args (ind_realargs body)
   saturated head size decomposed) as [actual [same arguments]].
 exists container,body,actual. repeat first [assumption|split].
Qed.
Lemma nested_selected_fresh_readback kn selected heads actual sources
 (fresh:nested_template_freshb declarations kn selected heads (map trans actual) sources) :
 (lookup_env Σ selected=None) * (selected<>kn) *
 All(fun h:nesting_head=>selected<>h.1.(inductive_mind)) heads * All(no_ind_occ selected) actual.
Proof.
 unfold nested_template_freshb in fresh.
 apply andb_and in fresh as [fresh _]. apply andb_and in fresh as [fresh actuals].
 apply andb_and in fresh as [fresh active]. apply andb_and in fresh as [missing different].
 assert(found:template_lookup declarations selected=None).
 { destruct(template_lookup declarations selected); [discriminate|reflexivity]. }
 assert(original:lookup_env Σ selected=None).
 { eapply nested_translated_fresh; eassumption. }
 assert(current:selected<>kn) by now apply ReflectEq.neqb.
 repeat split; try assumption.
 - apply forallb_All in active. eapply All_impl; [exact active|].
   intros head apart. now apply ReflectEq.neqb.
 - apply forallb_All in actuals. apply All_map_inv in actuals.
   eapply All_impl; [exact actuals|]. intros arg absent. now rw no_ind_occ_trans in absent.
Qed.
End Foreign.

(** * TemplateNestedPositivityOpeningSimulation *)

(** Forward translation of declarative container openings, including parameter
    lets, instantiated index domains and definitions, source order, and the
    worker-selected fresh marker. The normal-source execution theorem retains
    inspection accessibility and recursive-field completeness as hypotheses. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectPositivity TemplateNestedPositivityChecker.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICClosed PCUICGuardSpecification PCUICNestedPositivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateNestedPositivityChecker TemplateNestedPositivityReflection PartialFixpoint PCUICNestedPositivitySpec.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityChecker.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionBlock.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_prefix_app_absent kn xs ys
 (absent:forallb(template_no_ind_occ kn) ys) :
 nested_template_prefix kn(xs++ys)=nested_template_prefix kn xs.
Proof.
 assert(zero:nested_template_prefix kn ys=0).
 { pose proof(nested_template_prefix_minimal kn ys 0 absent). lia. }
 induction xs as [|x xs ih]; [exact zero|].
 change ((match nested_template_prefix kn(xs++ys) with 0=>if template_no_ind_occ kn x then 0 else 1 | S n=>S(S n) end) = (match nested_template_prefix kn xs with 0=>if template_no_ind_occ kn x then 0 else 1 | S n=>S(S n) end)). now rw ih.
Qed.

Lemma nested_prefix_suffix_complete kn depth args npars chosen
 (within:chosen<=npars)
 (closed:forallb(Ast.closedn depth) args)
 (absent:forallb(nested_template_absent kn depth)(skipn chosen args)) :
 forallb(nested_template_absent kn depth)
  (skipn(nested_template_prefix kn(firstn npars args)) args).
Proof.
 assert(tail:forallb(template_no_ind_occ kn)(skipn npars args)).
 { pose proof(nested_template_prefix_suffix_monotone kn depth args chosen npars within absent) as later.
   apply All_forallb. eapply All_impl; [exact(forallb_All _ _ later)|].
   intros arg free. unfold nested_template_absent in free. now apply andb_and in free as [_ free]. }
 assert(prefix:nested_template_prefix kn args=nested_template_prefix kn(firstn npars args)).
 { pose proof(nested_prefix_app_absent kn (firstn npars args) (skipn npars args) tail) as equal. now rw firstn_skipn in equal. }
 pose proof(nested_template_prefix_suffix kn args) as free. rw prefix in free.
 pose proof(forallb_skipn (Ast.closedn depth) (nested_template_prefix kn(firstn npars args)) args closed) as scoped.
 apply All_forallb. eapply All_impl; [exact(All_mix(forallb_All _ _ scoped)(forallb_All _ _ free))|].
 intros arg [scope absent_arg]. unfold nested_template_absent. now apply andb_and.
Qed.

Section Metadata.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).

Lemma nested_opening_metadata_trans kn Γ ind u args container body nrec
 (declared:declared_inductive Σ ind container body)
 (single:container.(ind_bodies)=[body])
 (indices:nested_indices_nonrecursive kn u container.(ind_params)(firstn container.(ind_npars) args) body)
 (index:ind.(inductive_ind)=0)(foreign:ind.(inductive_mind)<>kn)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (bounded:nrec<=container.(ind_npars))
 (recorded:nrec<=container.(ind_npars_rec))
 (arity:#|args|=ind_realargs body)
 (absent:All(fun occurrence_term => Box(no_block_occ kn Γ occurrence_term))(skipn nrec args))
 (closed:closedn #|Γ| (tInd ind u args)) :
 ∑ rawmd rawbody,
 (trans_minductive_body ind.(inductive_mind) container=Some rawmd) *
 (trans_one_ind_body ind.(inductive_mind) #|container.(ind_bodies)| #|container.(ind_params)|
   (abstract_ind_instance container) body=Some rawbody) *
 (template_inductive declarations ind=Some(rawmd,rawbody)) *
 nested_raw_open_valid kn #|Γ| ind u (map trans args) rawmd rawbody *
 In nrec(seq(nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))
   (S (nested_template_uniform_bound rawmd)-nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))) *
 (map(nested_template_source ind rawmd) rawbody.(Ast.Env.ind_ctors)=
   map(fun cd=>trans(nested_constructor_source ind.(inductive_mind) container body cd)) body.(ind_ctors)).
Proof.
 destruct(template_declared_inductive wfΣ translated declared) as [rawmd [rawbody [[block metadata] lookup]]].
 destruct(nested_translated_block_data _ _ _ block) as [params [instance npars]].
 assert(raw_single:#|rawmd.(Ast.Env.ind_bodies)|=1).
 { rw (template_translated_block_length _ _ _ block) single. reflexivity. }
 assert(raw_closed:forallb(Ast.closedn #|Γ|)(map trans args)).
 { apply All_forallb, All_map. eapply All_impl; [exact(forallb_All _ _ closed)|].
   intros arg scoped. now apply nested_trans_closed. }
 assert(raw_absent:forallb(nested_template_absent kn #|Γ|)(skipn nrec(map trans args))).
 { rw skipn_map. now apply nested_free_arguments. }
 assert(raw_valid:nested_raw_open_valid kn #|Γ| ind u (map trans args) rawmd rawbody).
 { unfold nested_raw_open_valid. cbn zeta. rw npars params.
   rw (template_translated_indices _ _ _ _ _ _ metadata) !trans_context_assumptions.
   rw firstn_map -(nested_indices_nonrecursive_trans kn u container.(ind_params)(firstn container.(ind_npars) args) body).
   rw indices index length_map arity (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared) -parameters.
   assert(apart:negb(eqb ind.(inductive_mind) kn)=true) by now apply ReflectEq.neqb.
   rw apart Nat.eqb_refl Nat.add_comm Nat.eqb_refl.
   rw -firstn_map.
   rw (nested_prefix_suffix_complete kn #|Γ| (map trans args) container.(ind_npars) nrec bounded raw_closed raw_absent).
   pose proof(nested_trans_closed (tInd ind u args) #|Γ| closed) as root_closed. cbn[trans] in root_closed. rw root_closed.
   destruct rawmd.(Ast.Env.ind_bodies) as [|a [|b rest]]; cbn in raw_single |- *; try lia; now rw Nat.eqb_refl. }
 assert(candidate:In nrec(seq(nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))
   (S (nested_template_uniform_bound rawmd)-nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args))))).
 { assert(recorded_raw:rawmd.(Ast.Env.ind_npars_rec)=container.(ind_npars_rec)).
   { unfold trans_minductive_body in block.
     destruct(map_option_out _)eqn:bs;cbn in block;inversion block;reflexivity. }
   assert(larger:In nrec(seq(nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))
     (S rawmd.(Ast.Env.ind_npars)-nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args))))).
   { rw npars. apply nested_template_prefix_cover;[exact bounded|].
     apply All_forallb. eapply All_impl;[exact(forallb_All _ _ raw_absent)|].
     intros arg free. unfold nested_template_absent in free. now apply andb_and in free as[_ free]. }
   apply in_seq in larger. rw npars in larger. apply in_seq. unfold nested_template_uniform_bound. rw npars recorded_raw.
   destruct(Nat.le_ge_cases container.(ind_npars) container.(ind_npars_rec))as[le|le];
   [rw (Nat.min_l _ _ le)|rw (Nat.min_r _ _ le)];lia. }

 assert(sources:map(nested_template_source ind rawmd) rawbody.(Ast.Env.ind_ctors)=
   map(fun cd=>trans(nested_constructor_source ind.(inductive_mind) container body cd)) body.(ind_ctors)).
 { rw(template_translated_inductive_constructors _ _ _ _ _ _ metadata) map_map single.
   destruct ind as [name idx]. cbn in index. subst idx. apply map_ext. intro cd.
   exact(nested_constructor_source_trans _ _ body _ _ block). }
 exists rawmd,rawbody. repeat split; assumption.
Qed.
End Metadata.

Section Execution.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 (hInj:forall universes, ∥ DeepTypeCtorInjStatement(Σ.1,universes) ∥)
 (hHeads:forall universes, ∥ DeclarativeNeutralInjectivity(Σ.1,universes) ∥)
 (hNorm:forall universes, ∥ PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(Σ.1,universes) ∥)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body).

Lemma nested_selected_constructor_sources_fresh selected heads args name container body rawmd rawbody
 (sources:map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors)=
   map(fun cd=>trans(nested_constructor_source name container body cd)) body.(ind_ctors))
 (fresh:nested_template_freshb declarations kn selected heads(map trans args)
   (map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors))) :
 All(fun cd=>no_ind_occ selected(nested_constructor_source name container body cd)) body.(ind_ctors).
Proof.
 unfold nested_template_freshb in fresh. apply andb_and in fresh as [_ fresh].
 rw sources forallb_map in fresh. apply forallb_All in fresh.
 eapply All_impl; [exact fresh|]. intros cd absent. now rw no_ind_occ_trans in absent.
Qed.

End Execution.

(** * TemplateNestedPositivityTypedOpeningSimulation *)

Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** Erase every declarative typed opening witness for executable candidate coverage. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityTypedChecker PCUICNestedPositivityAbstraction TemplateDirectInductiveCorrectness TemplateNestedPositivityReflection TemplateConversionFoundations PCUICNestedPositivitySpec TemplateNestedPositivityChecker TemplateBlockReadback TemplateConversionTwoContexts.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Fields.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 (kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).

Lemma nested_original_comparison_abstraction_trans name container body rawmd rawbody marker nrec cd output
 (block:trans_minductive_body name container=Some rawmd)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (metadata:trans_one_ind_body name 1 #|container.(ind_params)| (abstract_ind_instance container) body=Some rawbody)
 (typed:∑ T, typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
   (nested_constructor_source name container body cd) T)
 (abstraction:comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) marker (abstract_ind_instance container) nrec
   (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
   (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) output) :
 ∥ nested_typed_constructor_abstraction declarations (nested_positivity_environment_of Σ.1) (mkInd name 0) marker rawmd nrec
  (nested_template_source (mkInd name 0) rawmd
    (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd))
  (trans output) ∥.
Proof.
 destruct(nested_translated_block_data _ _ _ block)as [params [instance npars]].
 assert(universes:rawmd.(Ast.Env.ind_universes)=container.(ind_universes)).
 { unfold trans_minductive_body in block. destruct(map_option_out _)as[bodies|];cbn in block;
   inversion block;reflexivity. }
 destruct typed as[T typed].
 destruct(kernel_injectivity kernel (Σ.1,container.(ind_universes)) wfΣ)as[injectivity].
 destruct(kernel_normalization kernel (Σ.1,container.(ind_universes)) wfΣ)as[normalization].
 destruct(kernel_comparison kernel (Σ.1,container.(ind_universes)) wfΣ)as[comparison].
 pose proof(nested_common_abstraction_to_typed (Σ:=(Σ.1,container.(ind_universes))) wfΣ _ _ _ _ _ _ _ _ abstraction)as concrete.
 destruct(nested_typed_abstraction_trans (Σ:=(Σ.1,container.(ind_universes))) (hretroW:=hretroW) wfΣ injectivity
   normalization comparison translated (mkInd name 0) marker (abstract_ind_instance container)nrec
   _ _ _ _ concrete _ typed)as[raw].
 rw(nested_constructor_formal_parameters _ _ _ (eq_sym parameters)) map_map in raw.
 apply sq. unfold nested_typed_constructor_abstraction.
 rw(nested_typed_container_reader_environment declarations Σ.1 rawmd translated) universes params
   nested_typed_parameter_context_trans instance npars
   (nested_constructor_source_trans name container body cd rawmd block) firstn_map.
 exact raw.
Qed.

Lemma nested_typed_opening_payload_trans name u ps container body rawmd rawbody marker nrec
 (P:term->Type)(check:Ast.term->Type)
 (declared:declared_inductive Σ (mkInd name 0) container body)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (block:trans_minductive_body name container=Some rawmd)
 (metadata:trans_one_ind_body name 1 #|container.(ind_params)| (abstract_ind_instance container) body=Some rawbody)
 (fields:All(fun cd=>∑ abstracted,
   comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) marker (abstract_ind_instance container) nrec
    (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
    (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
   P abstracted) body.(ind_ctors))
 (complete:forall cd, In cd body.(ind_ctors) -> forall abstracted,
   comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) marker (abstract_ind_instance container) nrec
    (firstn nrec(to_extended_list(smash_context [] container.(ind_params))))
    (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted ->
   P abstracted ->
   ∥ check(trans(nested_constructor_instance u ps abstracted)) ∥) :
 ∥ All(fun source=>∑ abstracted,
  nested_typed_constructor_abstraction declarations (nested_positivity_environment_of Σ.1) (mkInd name 0) marker rawmd nrec source abstracted *
  check(Ast.subst0(List.rev(map trans ps))(subst_instance u abstracted)))
  (map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors)) ∥.
Proof.
 destruct(nested_translated_block_data _ _ _ block) as [params [instance npars]].
 pose proof(nested_declared_body_sources_typed (wfΣ:=wfΣ) name container body declared) as typed_sources.
 assert(paired:∥ All(fun cd=>∑ abstracted,
  nested_typed_constructor_abstraction declarations (nested_positivity_environment_of Σ.1) (mkInd name 0) marker rawmd nrec
   (nested_template_source (mkInd name 0) rawmd
    (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd)) (trans abstracted) *
  check(Ast.subst0(List.rev(map trans ps))(subst_instance u(trans abstracted)))) body.(ind_ctors) ∥).
 { revert typed_sources complete. induction fields as [|cd cds [abstracted [abstraction positive]] fields ih].
   - intros. apply sq. constructor.
   - intros typed_sources complete. destruct(nested_all_uncons typed_sources) as [typed remaining].
     destruct(nested_original_comparison_abstraction_trans name container body rawmd rawbody marker nrec cd abstracted
       block parameters metadata typed abstraction) as [raw].
     destruct(complete cd (or_introl eq_refl) abstracted abstraction positive) as [child].
     rw nested_constructor_instance_trans in child.
     destruct(ih remaining (fun c member output abstracts accepted=>
       complete c (or_intror member) output abstracts accepted)) as [tail].
     apply sq. constructor.
     + exists abstracted. split; assumption.
     + exact tail. }
 destruct paired as [paired].
 rw(template_translated_inductive_constructors _ _ _ _ _ _ metadata) map_map.
 apply sq, All_map. eapply All_impl; [exact paired|].
 intros cd [abstracted [abstraction positive]]. exists(trans abstracted). split; assumption.
Qed.
End Fields.

(** * TemplateNestedPositivityTypedFieldReadback *)

Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** Reflect original checked constructor fields at the container's abstract
    universes and parameter context into the shared comparison specification. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker TemplateNestedPositivityReflection PCUICNestedPositivityAbstraction TemplateDirectInductiveCorrectness TemplateConversionFoundations TemplateConversionTwoContexts.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAbstractUniverseIdentity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICCumulativitySpec PCUICCtxInst PCUICAnnotatedSmash PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICCaseInstantiation PCUICAstUtils PCUICSubslet PCUICClosed.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Readback.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(kernel:direct_kernel_assumptions)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
(** Note 71 at the root: the formal parameters of a block, read in its
    smashed parameter context, instantiate the whole parameter telescope of the
    block in every extension of that context. *)
(** Every declared member of a block, not only the first, receives the
    formal parameter instance. *)
Lemma nested_formal_parameter_instance_at md ind body nrec
 (declared:declared_inductive Σ.1 ind md body)
 (count:context_assumptions md.(ind_params)=md.(ind_npars))
 (local:wf_local (Σ.1,md.(ind_universes)) (smash_context [] md.(ind_params))):
 nested_parameter_instance (Σ:=(Σ.1,md.(ind_universes))) ind (abstract_ind_instance md)
   (smash_context [] md.(ind_params)) (map tRel(firstn nrec(List.rev(seq 0 md.(ind_npars))))).
Proof.
 pose proof(declared_inductive_wf_ext_wk Σ.1 md ind.(inductive_mind) wfΣ (proj1 declared))as wk.
 pose proof(onParams(on_declared_inductive (Σ:=Σ.1) (wfΣ:=wfΣ) declared).1)as wfparams.
 assert(identity:(ind_params md)@[abstract_ind_instance md]=ind_params md).
 { exact(abstract_typed_context_identity (Σ.1,md.(ind_universes)) _ wk wfparams). }
 set(S:=smash_context [] md.(ind_params)) in *.
 pose proof(closed_wf_local (Σ:=(Σ.1,md.(ind_universes))) wfΣ local)as closedS.
 rw -(nested_constructor_formal_parameters _ _ nrec count).
 exists md, body, (List.rev((ind_params md)@[abstract_ind_instance md])),
   (List.rev((ind_indices body)@[abstract_ind_instance md])), (skipn nrec(to_extended_list S)).
 split;[exact declared|split].
 - unfold ind_telescope. rw subst_instance_app_ctx /app_context List.rev_app_distr. reflexivity.
 - intros Δ wfΔ. rw firstn_skipn identity.
   apply ctx_inst_of_smash.
   + exact(PCUICWeakeningTyp.weaken_wf_local (Σ:=(Σ.1,md.(ind_universes))) (wfΣ:=wfΣ) _ wfΔ wfparams).
   + rw length_map to_extended_list_k_length /S context_assumptions_smash_context /=. reflexivity.
   + assert(base:subslet (Σ.1,md.(ind_universes)) S (List.rev(to_extended_list S)) S).
     { assert(wfS:wf_local (Σ.1,md.(ind_universes)) ([],,,S)) by (rw app_context_nil_l;exact local).
       pose proof(annotated_subslet_smash (Σ:=(Σ.1,md.(ind_universes)))
         (PCUICContextSelfInstantiation.unfolded_context_substitution_self S)
         (PCUICContextSelfInstantiation.unfolded_context_subslet_self (Σ:=(Σ.1,md.(ind_universes))) (wfΣ:=wfΣ) wfS))as h.
       rw (closed_ctx_lift _ _ _ closedS) in h.
       rw (PCUICConstructorObserver.observer_smash_assumptions (assumption_context_smash_nil _) []) in h.
       rw app_context_nil_l in h. exact h. }
     pose proof(PCUICContextSelfInstantiation.self_instantiation_subslet_lift (Σ:=(Σ.1,md.(ind_universes))) (wfΣ:=wfΣ) wfΔ base)as lifted.
     rw (closed_ctx_lift _ _ _ closedS) in lifted.
     rw -List.map_rev. exact lifted.
Qed.

Lemma nested_formal_parameter_instance name md ind other nrec
 (declared_any:declared_inductive Σ.1 ind md other)(named:ind.(inductive_mind)=name)
 (count:context_assumptions md.(ind_params)=md.(ind_npars))
 (local:wf_local (Σ.1,md.(ind_universes)) (smash_context [] md.(ind_params))):
 nested_parameter_instance (Σ:=(Σ.1,md.(ind_universes))) (mkInd name 0) (abstract_ind_instance md)
   (smash_context [] md.(ind_params)) (map tRel(firstn nrec(List.rev(seq 0 md.(ind_npars))))).
Proof.
 assert(first:∑ body, declared_inductive Σ.1 (mkInd name 0) md body).
 { destruct declared_any as [minductive nth].
   destruct(nth_error(ind_bodies md) 0)as [b|] eqn:e.
   - exists b. split;[cbn;rw -named;exact minductive|exact e].
   - exfalso. apply nth_error_None in e.
     assert(none:nth_error(ind_bodies md)(inductive_ind ind)=None) by (apply nth_error_None;lia).
     congruence. }
 destruct first as [body declared].
 exact(nested_formal_parameter_instance_at md _ body nrec declared count local).
Qed.

Lemma nested_original_typed_abstraction_reflect name md body cd raw marker nrec output T
 (block:trans_minductive_body name md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars))
 {ind other}(declared:declared_inductive Σ.1 ind md other)(named:ind.(inductive_mind)=name)
 (typed:typing (Σ.1,md.(ind_universes)) (smash_context [] md.(ind_params))
   (nested_constructor_source name md body cd) T)
 (abstraction:nested_typed_constructor_abstraction declarations (nested_positivity_environment_of Σ.1)
   (mkInd name 0) marker raw nrec
   (nested_template_source (mkInd name 0) raw
     (trans_constructor_body name 1 #|md.(ind_params)| (abstract_ind_instance md) cd)) output):
 ∥ ∑ result,comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,md.(ind_universes))
   (mkInd name 0) marker (abstract_ind_instance md) nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)result * (trans result=output) ∥.
Proof.
 destruct(nested_translated_block_data _ _ _ block)as [params [instance npars]].
 assert(universes:raw.(Ast.Env.ind_universes)=md.(ind_universes)).
 { unfold trans_minductive_body in block. destruct(map_option_out _)as [bodies|];cbn in block;
   inversion block;reflexivity. }
 unfold nested_typed_constructor_abstraction in abstraction.
 rw (nested_typed_container_reader_environment declarations Σ.1 raw translated) universes params
   nested_typed_parameter_context_trans instance
   (nested_constructor_source_trans name md body cd raw block) npars firstn_map in abstraction.
 destruct(kernel_injectivity kernel (Σ.1,md.(ind_universes)) wfΣ)as [injectivity].
 destruct(kernel_normalization kernel (Σ.1,md.(ind_universes)) wfΣ)as [normalization].
 destruct(kernel_comparison kernel (Σ.1,md.(ind_universes)) wfΣ)as [comparison].
 assert(formals:All(fun a=>∑ A,typing (Σ.1,md.(ind_universes)) (smash_context [] md.(ind_params)) a A)
   (map tRel(firstn nrec(List.rev(seq 0 md.(ind_npars)))))).
 { pose proof(nested_formal_prefix_typed _ nrec (typing_wf_local typed))as ready.
   rw smash_context_length /= count in ready. exact ready. }
 destruct(nested_typed_raw_abstraction_reflect (Σ:=(Σ.1,md.(ind_universes))) (hretroW:=hretroW) wfΣ injectivity normalization comparison translated
   (mkInd name 0) marker (abstract_ind_instance md)nrec _ _ _ _ abstraction _ eq_refl
   _ _ _ typed eq_refl eq_refl formals
   (nested_formal_parameter_instance name md ind other nrec declared named count (typing_wf_local typed)))as [[result [abstracts output_same]]].
 apply sq. exists result. split;[|exact output_same].
 rw (nested_constructor_formal_parameters _ _ _ count).
 exact(nested_typed_abstraction_to_common _ _ _ _ _ _ _ _ abstracts).
Qed.
End Readback.

(** * TemplateNestedPositivityTypedFieldInterpretation *)

Import TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** Typed raw field certificates imply comparison-based Common positivity. Symbolic
    fields carry closure, saturation and telescope invariants; only original
    checked container sources need typing. The opaque instantiation helper
    keeps recursive proof checking small. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICCaseInstantiation PCUICGuardSpecification PCUICPositivityReduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICClosedTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionFoundations TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateNestedPositivityChecker TemplateNestedPositivityReflection PCUICNestedPositivitySpec PCUICNestedPositivityTransport PCUICNestedPositivityAbstraction TemplateDirectInductiveCorrectness.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Interpretation.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) {hretroW:RetroknowledgeWellformed Σ} (kernel:direct_kernel_assumptions)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername) (md:mutual_inductive_body).
Let instance:=abstract_ind_instance md.
Let arities:=map ind_realargs md.(ind_bodies).
Lemma nested_typed_instantiated_field_reflect signature name container body cd rawmd marker nrec raw_abstracted u ps (Γ:context) T
 (models:nested_signature_models Σ signature)
 (block:trans_minductive_body name container=Some rawmd)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 {ind other}(declared:declared_inductive Σ.1 ind container other)(named:ind.(inductive_mind)=name)
 (owner_count:signature(mkInd name 0) None=Some(ind_realargs body))
 (marker_missing:signature(mkInd marker 0) None=None)
 (length_actual:#|ps|=#|smash_context [] container.(ind_params)|)
 (actual_saturated:forallb(nested_head_saturated signature) ps)
 (closed_arguments:forallb(closedn #|Γ|) ps)
 (typed:typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
   (nested_constructor_source name container body cd) T)
 (original:nested_typed_constructor_abstraction declarations(nested_positivity_environment_of Σ.1)
   (mkInd name 0)(mkInd marker 0)rawmd nrec
   (nested_template_source (mkInd name 0) rawmd
     (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd)) raw_abstracted) :
 ∥ ∑ abstracted,
   comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) (mkInd marker 0) (abstract_ind_instance container) nrec
     (firstn nrec (to_extended_list(smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
   (trans(nested_constructor_instance u ps abstracted)=
     Ast.subst0 (List.rev(map trans ps)) (subst_instance u raw_abstracted)) *
   closedn #|Γ| (nested_constructor_instance u ps abstracted) *
   nested_head_saturated (nested_signature_add signature (mkInd marker 0) (ind_realargs body-nrec))
     (nested_constructor_instance u ps abstracted) *
   nested_constructor_telescope (mkInd marker 0)
     (nested_constructor_instance u ps abstracted) ∥.
Proof.
 destruct(nested_original_typed_abstraction_reflect wfΣ kernel declarations translated
   name container body cd rawmd (mkInd marker 0)nrec raw_abstracted T block (eq_sym parameters) declared named typed original)
   as [[abstracted [abstraction output]]].
 pose(target_signature:=nested_signature_add signature (mkInd marker 0) (ind_realargs body-nrec)).
 assert(source_models:nested_signature_models (Σ.1,container.(ind_universes)) signature) by exact models.
 destruct(nested_translated_block_data _ _ _ block) as [_ [_ npars]].
         assert(source_sat:nested_head_saturated signature (nested_constructor_source name container body cd)).
         { exact(env_prop_typing typing_head_saturation (Σ.1,container.(ind_universes)) wfΣ _ _ _ typed signature source_models). }
         assert(field_sat:nested_head_saturated target_signature
           (nested_constructor_instance u ps abstracted)).
         { eapply (nested_comparison_instance_saturated (convSpec0 typing) (cf:=cf)(gc:=gc)(gcc:=gcc)(Σ:=(Σ.1,container.(ind_universes)))); [exact wfΣ|exact models|exact owner_count|exact marker_missing|exact abstraction|exact source_sat|].
           exact actual_saturated. }
         assert(field_closed:closedn #|Γ| (nested_constructor_instance u ps abstracted)).
         { eapply nested_comparison_constructor_instance_closed; [exact abstraction| |exact closed_arguments].
           rw length_actual. exact(subject_closed (Σ:=(Σ.1,container.(ind_universes))) (wfΣ:=wfΣ) typed). }
         assert(field_shape:nested_constructor_telescope (mkInd marker 0)
           (nested_constructor_instance u ps abstracted)).
         { apply nested_constructor_instance_telescope. eapply nested_comparison_abstraction_telescope; [exact abstraction|].
           apply nested_constructor_source_telescope. }
         assert(field_erased:trans(nested_constructor_instance u ps abstracted)=
           Ast.subst0 (List.rev(map trans ps)) (subst_instance u raw_abstracted)).
         { rw nested_constructor_instance_trans output. reflexivity. }
 apply sq. exists abstracted. repeat split; assumption.
Qed.
Lemma nested_rec_flags_extend Γ na sa A B :
 trans A=B -> nested_template_binder_flag declarations (nested_rec_flags Σ Γ) B :: nested_rec_flags Σ Γ = nested_rec_flags Σ (Γ,,vass na sa A).
Proof. intros <-. exact (nested_rec_flags_translated_extend Σ declarations translated Γ na sa A). Qed.

Fixpoint nested_typed_raw_argument_reflect heads rec depth raw
 (checked:nested_typed_raw_argument declarations(nested_positivity_environment_of Σ.1)kn instance arities heads rec depth raw) {struct checked} :
 forall (Γ:context) t signature, #|Γ|=depth -> rec=nested_rec_flags Σ Γ -> trans t=raw -> closedn #|Γ| t ->
 nested_head_saturated signature t -> nested_symbolic_signature Σ kn md heads signature ->
 All(fun h:nesting_head=>h.1.(inductive_mind)<>kn) heads ->
 ∥ comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ t ∥
with nested_typed_raw_container_reflect heads rec depth head u reduce raw
 (checked:nested_typed_raw_constructor declarations(nested_positivity_environment_of Σ.1)kn instance arities heads rec depth head u reduce raw) {struct checked} :
 forall (Γ:context) t signature, #|Γ|=depth -> rec=nested_rec_flags Σ Γ -> trans t=raw -> closedn #|Γ| t ->
 nested_head_saturated signature t -> nested_symbolic_signature Σ kn md heads signature ->
 All(fun h:nesting_head=>h.1.(inductive_mind)<>kn) heads ->
 nested_constructor_telescope head t -> ∥ comparison_positive_container (convSpec0 typing) Σ kn md heads Γ head u t ∥.
Proof.
 - destruct checked as
   [heads rec depth raw absent|heads rec depth na A B absent body|heads rec depth na b A B body|
    heads rec depth raw ind u args shape member absent|heads rec depth raw args ind u shape accepted absent|
    heads rec depth raw next step rest|heads rec depth raw ind u args rawmd rawbody marker nrec shape lookup opening captures fresh prefix fields];
   intros Γ t signature length flags erased closed saturated valid active; subst depth rec.
   + apply sq,cpa_closed. apply nested_field_absent; [exact closed|].
     unfold nested_template_absent in absent. apply andb_and in absent as [_ absent]. now rw erased.
   + destruct(template_trans_product_inv _ _ _ _ erased) as [sa [sb [domain [codomain [[same domain_erased] body_erased]]]]].
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     rw same in closed_core saturated_core. clear closed saturated.
     rename closed_core into closed, saturated_core into saturated.
     cut(∥ comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ (source_surface_core t) ∥);
       [intros [core]; exact(sq(comparison_positive_argument_core _ _ _ _ _ core))|rw same].
     cbn[closedn] in closed. apply andb_and in closed as [domain_closed body_closed].
     cbn[nested_head_saturated] in saturated. apply andb_and in saturated as [domain_sat body_sat].
     destruct(nested_typed_raw_argument_reflect _ _ _ _ body (Γ,,vass na sa domain) codomain signature eq_refl (nested_rec_flags_extend Γ na sa domain _ domain_erased) body_erased body_closed body_sat valid active) as [positive].
     apply sq. eapply cpa_product; [|exact positive]. apply nested_field_absent; [exact domain_closed|].
     unfold nested_template_absent in absent. apply andb_and in absent as [_ absent]. now rw domain_erased.
   + destruct(nested_trans_let_inv _ _ _ _ _ (source_surface_core_not_lift t) (eq_trans (template_trans_source_surface_core t) erased)) as [sa [value [domain [bodyterm [cache [[[same value_erased] domain_erased] body_erased]]]]]].
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     rw same in closed_core saturated_core. clear closed saturated.
     rename closed_core into closed, saturated_core into saturated.
     cut(∥ comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ (source_surface_core t) ∥);
       [intros [core]; exact(sq(comparison_positive_argument_core _ _ _ _ _ core))|rw same].
     destruct(nested_field_substitution_valid _ _ _ _ _ _ _ _ closed saturated) as [next_closed next_sat].
     assert(next_erased:trans(subst10 value bodyterm)=TemplateSyntaxSharing.shared_subst0 [b] B).
     { rw trans_subst body_erased. cbn. now rw value_erased. }
     destruct(nested_typed_raw_argument_reflect _ _ _ _ body Γ _ signature eq_refl eq_refl next_erased next_closed next_sat valid active) as [positive].
     apply sq. now apply cpa_let.
   + destruct(All_In _ _ _ member active) as [different]. apply sq,cpa_closed.
     eapply nested_active_head_closed; [exact closed|now rw erased|exact different|exact absent].
   + rw -erased in shape,accepted.
     destruct(nested_recursive_field_readback _ _ _ _ _ _ _ _ _ valid saturated shape accepted)
       as [body [actual [[[selected univ] same] arguments]]]. subst u.
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     rw same in closed_core saturated_core. clear closed saturated.
     rename closed_core into closed, saturated_core into saturated.
     cut(∥ comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ (source_surface_core t) ∥);
       [intros [core]; exact(sq(comparison_positive_argument_core _ _ _ _ _ core))|rw same].
     cbn[closedn] in closed. apply sq. eapply cpa_recursive with(body:=body); [| |exact selected].
     * cbn[nested_head_saturated] in saturated. apply andb_and in saturated as [count _].
       assert(found:signature ind None=Some(ind_realargs body)).
       { destruct selected as [owner chosen]. destruct ind as [ownerName idx]; cbn in owner,chosen |- *.
         subst ownerName. exact(nested_symbolic_current valid idx body chosen). }
       unfold nested_head_count in count. rw found in count. now apply Nat.eqb_eq in count.
     * apply nested_field_arguments_absent; [exact closed|now rw arguments].
   + rw -erased in step.
     destruct(nested_positivity_reduct_reflect wfΣ translated signature (nested_symbolic_models valid) t Γ next saturated step)
       as [[middle [result [[[chain _] last] result_erased]]]].
     pose proof(positivity_peel_closed Σ _ _ _ chain _ closed) as middle_closed.
     pose proof(positivity_peel_saturated wfΣ signature (nested_symbolic_models valid) _ _ _ chain saturated) as middle_sat.
     pose proof(positivity_step_closed _ _ _ _ last _ middle_closed) as result_closed.
     pose proof(nested_head_saturated_step wfΣ signature (nested_symbolic_models valid) _ _ _ last middle_sat) as result_sat.
     destruct(nested_typed_raw_argument_reflect _ _ _ _ rest Γ result signature eq_refl eq_refl result_erased result_closed result_sat valid active) as [positive].
     apply sq. apply(positivity_peel_comparison_argument _ _ _ _ _ _ chain).
     eapply cpa_reduction; [exact(pos_red_step _ _ _ _ _ last (pos_red_refl _ _ _))|exact positive].
   + rw -erased in shape.
     destruct(nested_foreign_field_readback wfΣ translated signature (nested_symbolic_models valid)
       kn #|Γ| t ind u args rawmd rawbody saturated shape lookup opening)
       as [container [body [actual [[[[declared block] body_translated] same] arguments]]]].
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     rw same in closed_core saturated_core. clear closed saturated.
     rename closed_core into closed, saturated_core into saturated.
     cut(∥ comparison_positive_argument (convSpec0 typing) Σ kn md heads Γ (source_surface_core t) ∥);
       [intros [core]; exact(sq(comparison_positive_argument_core _ _ _ _ _ core))|rw same].
     clear erased shape.
     destruct(nested_translated_block_data _ _ _ block) as [params [abstract_instance npars]].
     pose proof opening as opened. unfold nested_raw_open_valid in opened. cbn zeta in opened.
     apply andb_and in opened as [opened raw_closed]. apply andb_and in opened as [opened suffix].
     apply andb_and in opened as [opened independent]. apply andb_and in opened as [opened full_count].
     apply andb_and in opened as [opened parameters]. apply andb_and in opened as [opened foreign].
     apply andb_and in opened as [single index]. apply Nat.eqb_eq in index,parameters,full_count.
     apply ReflectEq.neqb in foreign.
     destruct ind as [name idx]; cbn in index; subst idx.
     assert(single_source:container.(ind_bodies)=[body]).
     { pose proof(template_translated_block_length _ _ _ block) as dimensions.
       assert(raw_length:#|rawmd.(Ast.Env.ind_bodies)|=1).
       { destruct rawmd.(Ast.Env.ind_bodies) as [|a [|b rest]]; cbn in single |- *; try discriminate; reflexivity. }
       rw raw_length in dimensions. pose proof(proj2 declared) as present.
       change (nth_error container.(ind_bodies) 0=Some body) in present.
       destruct container.(ind_bodies) as [|a [|b rest]]; cbn in dimensions,present |- *; try lia.
       now injection present as <-. }
     rw npars params trans_context_assumptions in parameters.
     assert(index_guard:nested_indices_nonrecursive kn u container.(ind_params)
       (firstn container.(ind_npars) actual) body).
     { rw nested_indices_nonrecursive_trans -firstn_map.
       rw npars params (template_translated_indices _ _ _ _ _ _ body_translated) -arguments in independent.
       exact independent. }
     assert(actual_arity:#|actual|=ind_realargs body).
     { rw -(length_map trans actual) arguments (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared) -parameters.
       rw npars (template_translated_indices _ _ _ _ _ _ body_translated) trans_context_assumptions in full_count.
       exact full_count. }
     pose proof(nested_template_uniform_bound_parameters rawmd)as count_bound.
     pose proof prefix as bounds. apply in_seq in bounds. destruct bounds as [lower upper].
     assert(bounded:nrec<=container.(ind_npars)) by (rw -npars; lia).
     pose proof(nested_template_prefix_suffix_monotone _ _ _ _ _ lower suffix) as tail_absent.
     assert(closed_arguments:forallb(closedn #|Γ|) actual) by exact closed.
     assert(absent_arguments:All(fun occurrence_term => Box(no_block_occ kn Γ occurrence_term))(skipn nrec actual)).
     { apply nested_field_arguments_absent; [now apply forallb_skipn|]. now rw -skipn_map arguments. }
     assert(actual_fresh:nested_template_freshb declarations kn marker heads (map trans actual)
        (map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors))) by now rw arguments.
     destruct(nested_selected_fresh_readback translated _ _ _ _ _ actual_fresh)
       as [[[missing current] head_fresh] argument_fresh].
     assert(marker_missing:signature(mkInd marker 0) None=None)
       by exact(nested_symbolic_missing valid marker missing current head_fresh).
     let target := constr:(nested_signature_add signature (mkInd marker 0) (ind_realargs body-nrec)) in
       pose(target_signature:=target).
     pose proof(nested_symbolic_extend _ _ _ _ _ _ u (ind_realargs body-nrec) valid missing current head_fresh) as extended.
     change (nested_symbolic_signature Σ kn md ((mkInd marker 0,u)::heads) target_signature) in extended.
     assert(target_active:All(fun h:nesting_head=>h.1.(inductive_mind)<>kn) ((mkInd marker 0,u)::heads))
       by (constructor; [exact current|exact active]).
     assert(owner_count:signature(mkInd name 0) None=Some(ind_realargs body))
       by exact(nested_declared_signature_count wfΣ signature (nested_symbolic_models valid) _ _ _ declared).
     assert(actual_saturated:forallb(nested_head_saturated signature) actual).
     { cbn[nested_head_saturated] in saturated. now apply andb_and in saturated as [_ saturated]. }
     pose proof(nested_declared_body_sources_typed (wfΣ:=wfΣ) name container body declared) as source_types.
     assert(source_order:map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors)=
       map(fun cd=>nested_template_source (mkInd name 0) rawmd
         (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd)) body.(ind_ctors)).
     { rw(template_translated_inductive_constructors _ _ _ _ _ _ body_translated) map_map single_source. reflexivity. }
     assert(length_actual:#|firstn container.(ind_npars) actual|=#|smash_context [] container.(ind_params)|).
     { rw length_firstn smash_context_length -parameters. apply Nat.min_l.
       rw actual_arity (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared) -parameters. cbn. lia. }
     assert(source_models:nested_signature_models (Σ.1,container.(ind_universes)) signature)
       by exact(nested_symbolic_models valid).
     pose proof(template_completed_environment_view wfΣ declarations translated) as view.
     pose proof(nested_template_environment_view_universes Σ container.(ind_universes) declarations view) as source_view.
     assert(open_length:#|nested_open_arguments container nrec actual|=#|smash_context [] container.(ind_params)|).
     { rw nested_open_arguments_length; [exact bounded|rw actual_arity (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared) -parameters; cbn; lia|].
       now rw smash_context_length -parameters. }
     assert(open_saturated:forallb(nested_head_saturated signature)(nested_open_arguments container nrec actual))
       by now apply nested_open_arguments_saturated.
     assert(open_closed:forallb(closedn #|Γ ,,, nested_open_context u container nrec actual|)(nested_open_arguments container nrec actual)).
     { rw app_context_length (nested_open_context_length u container nrec actual parameters).
       now apply nested_open_arguments_closed. }
     assert(open_depth:#|Γ ,,, nested_open_context u container nrec actual|=(rawmd.(Ast.Env.ind_npars)-nrec+#|Γ|)%nat).
     { rw app_context_length (nested_open_context_length u container nrec actual parameters) npars. reflexivity. }
     assert(open_flags:nested_template_open_flags declarations u rawmd nrec (firstn rawmd.(Ast.Env.ind_npars) args) (nested_rec_flags Σ Γ)=
       nested_rec_flags Σ (Γ ,,, nested_open_context u container nrec actual)).
     { rw nested_template_open_flags_firstn; [rw npars; exact bounded|].
       rw -arguments (nested_template_open_flags_agree declarations Σ (nested_declared_agree_translated Σ declarations translated) rawmd container u nrec actual Γ params npars).
       reflexivity. }
     assert(open_erased:map trans (nested_open_arguments container nrec actual)=
       nested_template_open_arguments rawmd nrec (firstn rawmd.(Ast.Env.ind_npars) args)).
     { rw nested_template_open_arguments_firstn; [rw npars; exact bounded|].
       rw -arguments (nested_template_open_arguments_trans rawmd container nrec actual npars). reflexivity. }
     assert(interpreted:∥ All (fun cd => ∑ abstracted,
       comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) (mkInd marker 0) (abstract_ind_instance container) nrec
         (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
         (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
       comparison_positive_container (convSpec0 typing) Σ kn md ((mkInd marker 0,u)::heads) (Γ ,,, nested_open_context u container nrec actual) (mkInd marker 0) u
         (nested_constructor_instance u (nested_open_arguments container nrec actual) abstracted)) body.(ind_ctors) ∥).
     { revert source_order source_types.
       generalize body.(ind_ctors) as constructors.
       revert fields.
       generalize (map (nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors)) as sources.
       intros sources fields0. revert sources fields0.
       fix traverse 2.
       intros sources fields0 constructors order typed_sources.
       destruct fields0 as [|source sources [raw_abstracted [abstracts child]] remaining].
       - destruct constructors; [apply sq;constructor|discriminate order].
       - destruct constructors as [|cd constructors]; [discriminate order|].
         change (source::sources =
           nested_template_source (mkInd name 0) rawmd (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd) ::
           map (fun c=>nested_template_source (mkInd name 0) rawmd (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) c)) constructors) in order. injection order as source_equal tail_equal.
         destruct(nested_all_uncons typed_sources) as [[T typed] typed_tail].
         pose proof abstracts as original. rw source_equal in original.
         destruct(nested_typed_instantiated_field_reflect signature name container body cd rawmd marker nrec raw_abstracted u (nested_open_arguments container nrec actual) (Γ ,,, nested_open_context u container nrec actual) T
           (nested_symbolic_models valid) block parameters declared eq_refl owner_count marker_missing open_length open_saturated open_closed typed original)
           as [[abstracted [[[[abstraction field_erased] field_closed] field_sat] field_shape]]].
         rw open_erased in field_erased.
         destruct(nested_typed_raw_container_reflect _ _ _ _ _ _ _ child (Γ ,,, nested_open_context u container nrec actual) _ target_signature open_depth open_flags field_erased field_closed field_sat extended target_active field_shape) as [positive].
         destruct(traverse sources remaining constructors tail_equal typed_tail) as [tail].
         apply sq. constructor; [exists abstracted;split;assumption|exact tail]. }
     destruct interpreted as [interpreted]. apply sq.
     eapply comparison_positive_argument_one_marker with (container:=container) (body:=body) (nrec:=nrec) (selected:=marker);
       try eassumption; try reflexivity.
     all: try solve [unfold nested_capture_free; rw -nested_template_capture_free_spec; cbn [trans];
       try rw -arguments; try rw arguments; exact captures].
     * eapply All_impl; [exact head_fresh|]. intros h evidence. exact (box evidence).
     * eapply All_impl; [exact argument_fresh|]. intros a evidence. exact (box evidence).
 - destruct checked as
   [heads rec depth head u reduce raw args erased_head absent|
    heads rec depth head u reduce na A B domain body|
    heads rec depth head u reduce na b A B body|
    heads rec depth head u raw next step rest];
   intros Γ t signature length flags erased closed saturated valid active telescope; subst depth rec.
   + rw -erased in erased_head.
     destruct(nested_telescope_conclusion_readback _ _ _ _ _ telescope erased_head) as [actual [same arguments]]. subst t.
     apply sq,cpc_conclusion. apply nested_field_arguments_absent; [exact closed|now rw arguments].
   + assert(plain:source_surface_core t=t) by (destruct telescope; reflexivity).
     destruct(template_trans_product_inv _ _ _ _ erased) as [sa [sb [A' [B' [[same domain_erased] body_erased]]]]]. rw plain in same. subst t.
     cbn[closedn] in closed. apply andb_and in closed as [domain_closed body_closed].
     cbn[nested_head_saturated] in saturated. apply andb_and in saturated as [domain_sat body_sat].
     assert(body_shape:nested_constructor_telescope head B') by now inversion telescope.
     destruct(nested_typed_raw_argument_reflect _ _ _ _ domain Γ A' signature eq_refl eq_refl domain_erased domain_closed domain_sat valid active) as [domain_positive].
     destruct(nested_typed_raw_container_reflect _ _ _ _ _ _ _ body (Γ,,vass na sa A') B' signature eq_refl (nested_rec_flags_extend Γ na sa A' _ domain_erased) body_erased body_closed body_sat valid active body_shape) as [body_positive].
     apply sq. now apply cpc_product.
   + destruct(nested_trans_let_inv t _ _ _ _ ltac:(destruct telescope; exact I) erased) as [sa [value [A' [B' [cache [[[same value_erased] domain_erased] body_erased]]]]]]. subst t.
     destruct(nested_field_substitution_valid _ _ _ _ _ _ _ _ closed saturated) as [next_closed next_sat].
     assert(next_erased:trans(subst10 value B')=TemplateSyntaxSharing.shared_subst0 [b] B).
     { rw trans_subst body_erased. cbn. now rw value_erased. }
     assert(next_shape:nested_constructor_telescope head(subst10 value B')).
     { apply nested_constructor_telescope_subst. now inversion telescope. }
     destruct(nested_typed_raw_container_reflect _ _ _ _ _ _ _ body Γ _ signature eq_refl eq_refl next_erased next_closed next_sat valid active next_shape) as [positive].
     apply sq. now apply cpc_let.
   + rw -erased in step.
     destruct(nested_positivity_reduct_reflect wfΣ translated signature (nested_symbolic_models valid) t Γ next saturated step)
       as [[middle [result [[[chain _] last] result_erased]]]].
     pose proof(positivity_peel_closed Σ _ _ _ chain _ closed) as middle_closed.
     pose proof(positivity_peel_saturated wfΣ signature (nested_symbolic_models valid) _ _ _ chain saturated) as middle_sat.
     pose proof(positivity_step_closed _ _ _ _ last _ middle_closed) as result_closed.
     pose proof(nested_head_saturated_step wfΣ signature (nested_symbolic_models valid) _ _ _ last middle_sat) as result_sat.
     pose proof(positivity_reduction_snoc _ _ _ _ (positivity_peel_telescope _ _ _ _ chain telescope) last) as reduces.
     assert(result_shape:nested_constructor_telescope head result) by (eapply nested_constructor_telescope_reduction; eassumption).
     destruct(nested_typed_raw_container_reflect _ _ _ _ _ _ _ rest Γ result signature eq_refl eq_refl result_erased result_closed result_sat valid active result_shape) as [positive].
     apply sq. eapply cpc_reduction; [exact reduces|exact positive].
Defined.
Lemma nested_typed_raw_constructor_reflect i heads rec depth head u reduce raw
 (checked:nested_typed_raw_constructor declarations(nested_positivity_environment_of Σ.1)kn instance arities heads rec depth head u reduce raw) :
 heads=[] -> head=mkInd kn i -> u=instance -> reduce=false ->
 forall (Γ:context) t signature, #|Γ|=depth -> rec=nested_rec_flags Σ Γ -> trans t=raw -> closedn #|Γ| t ->
 nested_head_saturated signature t -> nested_symbolic_signature Σ kn md [] signature ->
 nested_constructor_telescope (mkInd kn i) t -> ∥ comparison_positive_constructor (convSpec0 typing) Σ kn md i Γ t ∥.
Proof.
 revert heads rec depth head u reduce raw checked. fix outer 8.
 intros heads rec depth head u reduce raw checked.
 destruct checked as
   [heads rec depth head u reduce raw args erased_head absent|
    heads rec depth head u reduce na A B domain body|
    heads rec depth head u reduce na b A B body|
    heads rec depth head u raw next step rest];
   intros heads_equal head_equal instance_equal reduce_equal;
   try discriminate; subst heads head u reduce;
   intros Γ t signature length flags erased closed saturated valid telescope; subst depth rec.
 - rw -erased in erased_head.
   destruct(nested_telescope_conclusion_readback _ _ _ _ _ telescope erased_head) as [actual [same arguments]]. subst t.
   apply sq,cpc_outer_conclusion. apply nested_field_arguments_absent; [exact closed|now rw arguments].
 - assert(plain:source_surface_core t=t) by (destruct telescope; reflexivity).
     destruct(template_trans_product_inv _ _ _ _ erased) as [sa [sb [A' [B' [[same domain_erased] body_erased]]]]]. rw plain in same. subst t.
   cbn[closedn] in closed. apply andb_and in closed as [domain_closed body_closed].
   cbn[nested_head_saturated] in saturated. apply andb_and in saturated as [domain_sat body_sat].
   assert(body_shape:nested_constructor_telescope (mkInd kn i) B') by now inversion telescope.
   destruct(nested_typed_raw_argument_reflect _ _ _ _ domain Γ A' signature eq_refl eq_refl domain_erased domain_closed domain_sat valid All_nil) as [domain_positive].
   destruct(outer _ _ _ _ _ _ _ body eq_refl eq_refl eq_refl eq_refl (Γ,,vass na sa A') B' signature eq_refl (nested_rec_flags_extend Γ na sa A' _ domain_erased) body_erased body_closed body_sat valid body_shape) as [body_positive].
   apply sq. now apply cpc_outer_product.
 - destruct(nested_trans_let_inv t _ _ _ _ ltac:(destruct telescope; exact I) erased) as [sa [value [A' [B' [cache [[[same value_erased] domain_erased] body_erased]]]]]]. subst t.
   destruct(nested_field_substitution_valid _ _ _ _ _ _ _ _ closed saturated) as [next_closed next_sat].
   assert(next_erased:trans(subst10 value B')=Ast.subst0 [b] B).
   { rw trans_subst body_erased. cbn. now rw value_erased. }
   assert(next_shape:nested_constructor_telescope (mkInd kn i)(subst10 value B')).
   { apply nested_constructor_telescope_subst. now inversion telescope. }
   destruct(outer _ _ _ _ _ _ _ body eq_refl eq_refl eq_refl eq_refl Γ _ signature eq_refl eq_refl next_erased next_closed next_sat valid next_shape) as [positive].
   apply sq. now apply cpc_outer_let.
Qed.
End Interpretation.

(** * TemplateNestedPositivityTypedCorrectness *)

Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(** Accepted typed exhaustive executions imply the comparison-based Common
    positivity judgment in the completed prefix. The Boolean entry point retains
    an explicit domain proof. This is the judgment used by constructor
    well-formedness; general termination remains a separate obligation. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICClosedTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PartialFixpoint TemplateConversion TemplateConversionFoundations TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker TemplateDirectInductiveCorrectness TemplateDirectConstructorCheck TemplateBlockReadback TemplateConstructorReadback PCUICNestedPositivitySpec.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition check_template_nested_typed_positive_block declarations constraints kn rawmd
 (domain:defined(template_nested_typed_positive_block declarations constraints kn rawmd)) : bool :=
 value(template_nested_typed_positive_block declarations constraints kn rawmd)domain.
Lemma check_template_nested_typed_positive_block_executes declarations constraints kn rawmd domain :
 template_nested_typed_positive_block declarations constraints kn rawmd ↦
   check_template_nested_typed_positive_block declarations constraints kn rawmd domain.
Proof. apply(proj2(hasdef_equiv _ _ domain)). reflexivity. Qed.

Section Correctness.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ} (kernel:direct_kernel_assumptions)
 (kn:kername) (md:mutual_inductive_body)
 (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Theorem template_nested_typed_argument_sound Γ t T
 (typed:typing (arities_env Σ kn md) Γ t T)
 (execution:template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies))(nt_argument [] None (nested_rec_flags Σ Γ) #|Γ| (trans t)) ↦ true) :
 ∥ comparison_positive_argument (convSpec0 typing) Σ kn md [] Γ t ∥.
Proof.
 apply (proj2(computational_pfix_graph_iff _ _ _)) in execution.
 destruct(nested_typed_exhaustive_argument_raw_sound _ _ _ _ _ _ _ _ _ _ execution) as [checked].
 exact(nested_typed_raw_argument_reflect wfΣ kernel declarations translated kn md _ _ _ _ checked
   Γ t _ eq_refl eq_refl eq_refl (subject_closed (wfΣ:=wfAr) typed)
   (nested_typed_head_saturated wfAr typed)
   (nested_arities_symbolic_signature wfΣ kn md wfAr fresh) All_nil).
Qed.
Theorem template_nested_typed_constructor_sound i t T
 (typed:typing (arities_env Σ kn md) [] t T)
 (shape:nested_constructor_telescope(mkInd kn i) t)
 (execution:template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies))(nt_constructor [] None [] 0 (mkInd kn i) (abstract_ind_instance md) false (trans t)) ↦ true) :
 ∥ comparison_positive_constructor (convSpec0 typing) Σ kn md i [] t ∥.
Proof.
 apply (proj2(computational_pfix_graph_iff _ _ _)) in execution.
 destruct(nested_typed_exhaustive_constructor_raw_sound _ _ _ _ _ _ _ _ _ _ _ _ _ execution) as [checked].
 exact(nested_typed_raw_constructor_reflect wfΣ kernel declarations translated kn md i _ _ _ _ _ _ _ checked
   eq_refl eq_refl eq_refl eq_refl [] t _ eq_refl eq_refl eq_refl (subject_closed (wfΣ:=wfAr) typed)
   (nested_typed_head_saturated wfAr typed)
   (nested_arities_symbolic_signature wfΣ kn md wfAr fresh) shape).
Qed.
Definition nested_typed_constructor_input i (raw:Ast.Env.constructor_body) (cd:constructor_body) : Type :=
 (∑ T, typing (arities_env Σ kn md) [] cd.(cstr_type) T) *
 (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md) cd=raw) *
 nested_constructor_telescope(mkInd kn i) cd.(cstr_type).
Theorem template_nested_typed_constructors_sound rawmd i rawconstructors constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2 (nested_typed_constructor_input i) rawconstructors constructors)
 (execution:nested_typed_exhaustive_check_constructors declarations(nested_positivity_environment_of Σ.1)kn rawmd
   (map ind_realargs md.(ind_bodies)) i rawconstructors ↦ true) :
 ∥ All (fun cd=>comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type)) constructors ∥.
Proof.
 induction inputs as [|raw cd raws cds [[typed encoded] shape] inputs ih].
 - apply sq. constructor.
 - apply nested_partial_bind_inv in execution as [[|] [head tail]].
   + destruct(ih tail) as [rest]. destruct typed as [T typed].
     cbn in head. rw instance bodycount -encoded in head.
     destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
       (abstract_ind_instance md) cd) as [args [indices erased]]. rw erased in head.
     destruct(template_nested_typed_constructor_sound i _ _ typed shape head) as [positive].
     apply sq. now constructor.
   + destruct tail as [defined impossible]. discriminate(impossible defined).
Qed.
Theorem template_nested_typed_bodies_sound rawmd start rawbodies bodies
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i (fun i raw body=>All2 (nested_typed_constructor_input i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) start rawbodies bodies)
 (execution:nested_typed_exhaustive_check_bodies declarations(nested_positivity_environment_of Σ.1)kn rawmd
   (map ind_realargs md.(ind_bodies)) start rawbodies ↦ true) :
 ∥ Alli (fun i body=>All (fun cd=>comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors)) start bodies ∥.
Proof.
 induction inputs as [|start raw body raws bodies head inputs ih].
 - apply sq. constructor.
 - apply nested_partial_bind_inv in execution as [[|] [first tail]].
   + destruct(ih tail) as [rest].
     destruct(template_nested_typed_constructors_sound rawmd start _ _ instance bodycount head first) as [positive].
     apply sq. now constructor.
   + destruct tail as [defined impossible]. discriminate(impossible defined).
Qed.
Theorem template_nested_typed_block_sound rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map (fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
    rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i (fun i raw body=>All2 (nested_typed_constructor_input i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 rawmd.(Ast.Env.ind_bodies) md.(ind_bodies))
 (execution:template_nested_typed_positive_block declarations(nested_positivity_environment_of Σ.1)kn rawmd ↦ true) :
 ∥ Alli (fun i body=>All (fun cd=>comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors)) 0 md.(ind_bodies) ∥.
Proof.
 unfold template_nested_typed_positive_block in execution. rw arities in execution.
 eapply template_nested_typed_bodies_sound; eassumption.
Qed.
Theorem check_template_nested_typed_positive_block_sound rawmd domain
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
   rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 rawmd.(Ast.Env.ind_bodies) md.(ind_bodies)) :
 check_template_nested_typed_positive_block declarations(nested_positivity_environment_of Σ.1)kn rawmd domain=true ->
 ∥ Alli(fun i body=>All(fun cd=>comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors)) 0 md.(ind_bodies) ∥.
Proof.
 intro accepted.
 pose proof(check_template_nested_typed_positive_block_executes declarations(nested_positivity_environment_of Σ.1)kn rawmd domain)as execution.
 rw accepted in execution. eapply template_nested_typed_block_sound; eassumption.
Qed.
End Correctness.
