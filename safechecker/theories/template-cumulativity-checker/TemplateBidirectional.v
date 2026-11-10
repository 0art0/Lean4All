(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config Universes BasicAst.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICConversionBoundary PCUICClosed PCUICUnivSubst PCUICPrimitiveFree PCUICAstUtils PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICSubstitution PCUICWfUniverses PCUICAnnotatedSpine PCUICCumulativitySpec PCUICEquality.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv PCUICNormalComparisonInduction PCUICDeepNormal PCUICNormalCertificate PCUICNormalInjectivity PCUICComputationalNormalComparison.
From Stdlib Require ssreflect ssrbool.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require PCUICSafeConversion PCUICSafeConversionComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Equations Require Equations.

(** * PCUICGlobalTelescopeClosure *)
(** Global head telescopes introduce no variables from a local context. *)
Import utils.
Import config Universes.
Import PCUICAst PCUICTyping PCUICConversionBoundary PCUICClosed PCUICUnivSubst.
Import PCUICClosedTyp.
Import PCUICUnivSubstitutionConv.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma declared_inductive_telescope_closed {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) ind md id u (declared : declared_inductive Σ ind md id) :
  closed_ctx (ind_telescope md id u).
Proof.
  unfold ind_telescope. rw closedn_subst_instance_context.
  exact (closed_wf_local (Σ := (Σ.1, md.(ind_universes))) w (conv_boundary_ind_telescope_decl (wfΣ := w) declared)).
Qed.

Lemma declared_constructor_telescope_closed {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) ind k md id cd u (declared : declared_constructor Σ (ind, k) md id cd) :
  closed_ctx (cstr_telescope ind md cd u).
Proof.
  unfold cstr_telescope. rw -subst_instance_app_ctx closedn_subst_instance_context.
  exact (closed_wf_local (Σ := (Σ.1, md.(ind_universes))) w (conv_boundary_cstr_telescope_decl (wfΣ := w) declared)).
Qed.

(** * TemplateBidirectional *)
Set Default Goal Selector "1".
Import PCUICPrimitiveFree.
Import PCUICNormalComparisonInduction.
(** * Bidirectional annotation recovery

    These are elaboration judgments on unannotated Template syntax. Inference
    constructs a PCUIC term and its type; checking verifies an expected type;
    sorting and product exposure use computational reduction. Casts are checked
    and then removed. Applied global heads are represented by saturated nodes.

    Unlike an annotation oracle, the inference constructors describe which
    recursive checks produce each missing field. The recovery theorem below
    derives typing of the recovered term from these checks. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICSubstitution PCUICWfUniverses PCUICAnnotatedSpine PCUICConversionBoundary PCUICCumulativitySpec PCUICEquality PCUICClosed.
Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalInjectivity PCUICComputationalNormalComparison.
Import PCUICToTemplate.
Import PCUICSafeConversion PCUICSafeConversionComplete.
Import Equations.
Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Readback records precisely the permitted changes to the input syntax.
    This is a syntactic adaptation relation, not Template declarative conversion. *)
Inductive template_adaptation : Ast.term -> Ast.term -> Type :=
| adapt_refl t : template_adaptation t t
| adapt_array u xs d A xs' d' A' :
    All2 template_adaptation xs xs' -> template_adaptation d d' -> template_adaptation A A' ->
    template_adaptation (Ast.tArray u xs d A) (Ast.tArray u xs' d' A')
| adapt_cast t kind A t' : template_adaptation t t' ->
    template_adaptation (Ast.tCast t kind A) t'
| adapt_prod na A B A' B' : template_adaptation A A' -> template_adaptation B B' ->
    template_adaptation (Ast.tProd na A B) (Ast.tProd na A' B')
| adapt_lambda na A b A' b' : template_adaptation A A' -> template_adaptation b b' ->
    template_adaptation (Ast.tLambda na A b) (Ast.tLambda na A' b')
| adapt_let na b A t b' A' t' :
    template_adaptation b b' -> template_adaptation A A' -> template_adaptation t t' ->
    template_adaptation (Ast.tLetIn na b A t) (Ast.tLetIn na b' A' t')
| adapt_apps f args f' args' : template_adaptation f f' -> All2 template_adaptation args args' ->
    template_adaptation (Ast.mkApps f args) (Ast.mkApps f' args')
| adapt_proj p c c' : template_adaptation c c' ->
    template_adaptation (Ast.tProj p c) (Ast.tProj p c')
| adapt_case ci p p' c c' brs brs' :
    Ast.puinst p = Ast.puinst p' -> Ast.pcontext p = Ast.pcontext p' ->
    All2 template_adaptation (Ast.pparams p) (Ast.pparams p') ->
    template_adaptation (Ast.preturn p) (Ast.preturn p') -> template_adaptation c c' ->
    All2 (fun b b' => (Ast.bcontext b = Ast.bcontext b') *
      template_adaptation (Ast.bbody b) (Ast.bbody b')) brs brs' ->
    template_adaptation (Ast.tCase ci p c brs) (Ast.tCase ci p' c' brs')
| adapt_fix raw ds n :
    All2 (fun d d' =>
      (TemplateBasicAst.dname d = TemplateBasicAst.dname d') *
      ((TemplateBasicAst.rarg d = TemplateBasicAst.rarg d') *
       (template_adaptation (TemplateBasicAst.dtype d) (TemplateBasicAst.dtype d') *
        template_adaptation (TemplateBasicAst.dbody d) (TemplateBasicAst.dbody d')))) raw ds ->
    template_adaptation (Ast.tFix raw n) (Ast.tFix ds n)
| adapt_cofix raw ds n :
    All2 (fun d d' =>
      (TemplateBasicAst.dname d = TemplateBasicAst.dname d') *
      ((TemplateBasicAst.rarg d = TemplateBasicAst.rarg d') *
       (template_adaptation (TemplateBasicAst.dtype d) (TemplateBasicAst.dtype d') *
        template_adaptation (TemplateBasicAst.dbody d) (TemplateBasicAst.dbody d')))) raw ds ->
    template_adaptation (Ast.tCoFix raw n) (Ast.tCoFix ds n)
| adapt_ind_eta ind inst Δ T s :
    closed_ctx Δ ->
    template_adaptation (Ast.tInd ind inst)
      (trans (it_mkLambda_or_LetIn Δ T s (tInd ind inst (to_extended_list Δ))))
| adapt_construct_eta ind k inst Δ T s :
    closed_ctx Δ ->
    template_adaptation (Ast.tConstruct ind k inst)
      (trans (it_mkLambda_or_LetIn Δ T s (tConstruct ind k inst (to_extended_list Δ)))).

Section Bidirectional.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

(** Structural case constraints carry no typing evidence. *)
Record case_annotation_constraints ci (p : predicate term) ps md id indices := {
  recovery_case_npars : md.(ind_npars) = ci.(ci_npar);
  recovery_case_predicate : wf_predicate md id p;
  recovery_case_instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst);
  recovery_case_context : eq_context_upto_names p.(pcontext)
    (ind_predicate_context ci.(ci_ind) md id);
  recovery_case_elimination : is_allowed_ind_elimination id.(ind_kelim) ps;
  recovery_case_relevance : isSortRel ps ci.(ci_relevance);
  recovery_case_finite : isCoFinite md.(ind_finite) = false;
  recovery_case_eta : eta_record id = false;
  recovery_case_indices : p.(pindices) = indices;
  recovery_case_sort : p.(psort) = ps
}.

(** The sort a sort lives at.  The conversion checker compares two TYPES at
    this sort, and takes the certificate propositionally. *)
Definition sort_sorting {Γ s A} (h : typing Σ Γ A (tSort s)) :
    ∥ typing Σ Γ (tSort s) (tSort (Sort.super s)) ∥.
Proof.
  apply sq. apply type_Sort;
    [exact (typing_wf_local h)|exact (typing_wf_sort wfΣ h)].
Defined.

Inductive elaboration_judgment : Type :=
| ej_infer (Γ : context) (input : Ast.term) (output inferred_type : term)
| ej_check (Γ : context) (input : Ast.term) (output expected_type : term)
| ej_sort (Γ : context) (input : Ast.term) (output : term) (s : sort)
| ej_product (Γ : context) (input : Ast.term) (output : term)
    (na : aname) (sA sB : sort) (A B : term)
| ej_arguments (Γ : context) (inputs : list Ast.term) (outputs : list term) (telescope : context)
| ej_context (Γ telescope : context)
| ej_inductive (Γ : context) (input : Ast.term) (output : term)
    (ind : inductive) (inst : Instance.t) (args : list term)
| ej_mfix (Γ Ξ : context) (raw : list (TemplateBasicAst.def Ast.term)) (ds : mfixpoint)
| ej_branches (Γ : context) (ci : case_info) (p : predicate term) (ps : sort)
    (md : mutual_inductive_body) (id : one_inductive_body) (ptm : term) (n : nat)
    (cds : list constructor_body) (raw : list (Ast.branch Ast.term)) (brs : list (branch term)).

(** The expected types in the conversion rule are already annotated types.
    Their sorting certificates are checked preconditions, not typing premises
    for the Template term being elaborated. The equality test is the safe
    conversion checker, so success cannot be obtained by merely guessing fields. *)
Inductive annotation_derivation : elaboration_judgment -> Type :=
| annotate_Rel Γ n decl :
    nth_error Γ n = Some decl ->
    annotation_derivation (ej_infer Γ (Ast.tRel n) (tRel n) (lift0 (S n) decl.(decl_type)))
| annotate_Sort Γ s :
    wf_sort Σ s ->
    annotation_derivation (ej_infer Γ (Ast.tSort s) (tSort s) (tSort (Sort.super s)))
| annotate_Prod Γ na rawA rawB A B sA sB :
    annotation_derivation (ej_sort Γ rawA A sA) -> isSortRel sA na.(binder_relevance) ->
    annotation_derivation (ej_sort (Γ ,, vass na sA A) rawB B sB) ->
    annotation_derivation (ej_infer Γ (Ast.tProd na rawA rawB)
      (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)))
| annotate_Lambda Γ na rawA rawbody A body B sA sB :
    annotation_derivation (ej_sort Γ rawA A sA) -> isSortRel sA na.(binder_relevance) ->
    annotation_derivation (ej_infer (Γ ,, vass na sA A) rawbody body B) ->
    annotation_derivation (ej_sort (Γ ,, vass na sA A) (trans B) B sB) ->
    annotation_derivation (ej_infer Γ (Ast.tLambda na rawA rawbody)
      (tLambda na sA sB A B body) (tProd na sA sB A B))
| annotate_LetIn Γ na rawvalue rawA rawbody value A body B sA sB :
    annotation_derivation (ej_sort Γ rawA A sA) -> isSortRel sA na.(binder_relevance) ->
    annotation_derivation (ej_check Γ rawvalue value A) ->
    annotation_derivation (ej_infer (Γ ,, vdef na sA value A) rawbody body B) ->
    annotation_derivation (ej_sort (Γ ,, vdef na sA value A) (trans B) B sB) ->
    annotation_derivation (ej_infer Γ (Ast.tLetIn na rawvalue rawA rawbody)
      (tLetIn na sA value A body B) (subst0 [value] B))
| annotate_App Γ rawf rawa f a na A B sA sB :
    annotation_derivation (ej_product Γ rawf f na sA sB A B) ->
    annotation_derivation (ej_check Γ rawa a A) ->
    annotation_derivation (ej_infer Γ (Ast.mkApps rawf [rawa])
      (tApp na sA sB A B f a) (subst0 [a] B))
| annotate_Cast Γ rawt rawA kind t A s :
    annotation_derivation (ej_sort Γ rawA A s) ->
    annotation_derivation (ej_check Γ rawt t A) ->
    annotation_derivation (ej_infer Γ (Ast.tCast rawt kind rawA) t A)
| annotate_Const Γ c inst decl :
    declared_constant Σ c decl -> consistent_instance_ext Σ decl.(cst_universes) inst ->
    annotation_derivation (ej_infer Γ (Ast.tConst c inst) (tConst c inst) decl.(cst_type)@[inst])
| annotate_Ind Γ ind inst rawargs args md id :
    declared_inductive Σ ind md id -> consistent_instance_ext Σ md.(ind_universes) inst ->
    annotation_derivation (ej_arguments Γ rawargs args (List.rev (ind_telescope md id inst))) ->
    annotation_derivation (ej_infer Γ (Ast.mkApps (Ast.tInd ind inst) rawargs)
      (tInd ind inst args) (tSort id.(ind_sort)@[inst]))
| annotate_Construct Γ ind k inst rawargs args md id cd :
    declared_constructor Σ (ind, k) md id cd -> consistent_instance_ext Σ md.(ind_universes) inst ->
    annotation_derivation (ej_arguments Γ rawargs args (List.rev (cstr_telescope ind md cd inst))) ->
    annotation_derivation (ej_infer Γ (Ast.mkApps (Ast.tConstruct ind k inst) rawargs)
      (tConstruct ind k inst args) (cstr_node_type ind md cd inst args))
| annotate_Proj Γ p rawc c u args s md id cd pd :
    declared_projection Σ p md id cd pd ->
    consistent_instance_ext Σ md.(ind_universes) u ->
    annotation_derivation (ej_inductive Γ rawc c p.(proj_ind) u args) ->
    #|args| = ind_npars md ->
    annotation_derivation (ej_arguments Γ (List.map trans args) args
      (List.rev (subst_instance u (ind_params md : context)))) ->
    let T := subst0 (c :: List.rev args) pd.(proj_type)@[u] in
    annotation_derivation (ej_sort Γ (trans T) T s) ->
    compare_sort Σ Conv (subst_instance_sort u pd.(proj_sort)) s ->
    annotation_derivation (ej_infer Γ (Ast.tProj p rawc) (tProj p u args s c) T)
(** Bare heads are expanded over their declaration telescope. Partial
    applications can then use [annotate_App] repeatedly. *)
| annotate_Ind_eta Γ ind inst md id s :
    declared_inductive Σ ind md id -> consistent_instance_ext Σ md.(ind_universes) inst ->
    let Δ := ind_telescope md id inst in
    let args := to_extended_list Δ in
    let T := tSort id.(ind_sort)@[inst] in
    annotation_derivation (ej_context Γ Δ) ->
    annotation_derivation (ej_arguments (Γ ,,, Δ) (List.map trans args) args (List.rev Δ)) ->
    annotation_derivation (ej_sort (Γ ,,, Δ) (trans T) T s) ->
    annotation_derivation (ej_infer Γ (Ast.tInd ind inst)
      (it_mkLambda_or_LetIn Δ T s (tInd ind inst args))
      (it_type_of_lambda_or_LetIn Δ (T, s)).1)
| annotate_Construct_eta Γ ind k inst md id cd s :
    declared_constructor Σ (ind, k) md id cd -> consistent_instance_ext Σ md.(ind_universes) inst ->
    let Δ := cstr_telescope ind md cd inst in
    let args := to_extended_list Δ in
    let T := cstr_node_type ind md cd inst args in
    annotation_derivation (ej_context Γ Δ) ->
    annotation_derivation (ej_arguments (Γ ,,, Δ) (List.map trans args) args (List.rev Δ)) ->
    annotation_derivation (ej_sort (Γ ,,, Δ) (trans T) T s) ->
    annotation_derivation (ej_infer Γ (Ast.tConstruct ind k inst)
      (it_mkLambda_or_LetIn Δ T s (tConstruct ind k inst args))
      (it_type_of_lambda_or_LetIn Δ (T, s)).1)
| annotate_Case Γ ci rawp p rawc c rawbrs brs indices ps md id :
    declared_inductive Σ ci.(ci_ind) md id ->
    Ast.puinst rawp = p.(puinst) ->
    Ast.pcontext rawp = List.map decl_name p.(pcontext) ->
    case_annotation_constraints ci p ps md id indices -> wf_branches id brs ->
    annotation_derivation (ej_arguments Γ (Ast.pparams rawp) p.(pparams)
      (List.rev (subst_instance p.(puinst) (ind_params md : context)))) ->
    let predctx := case_predicate_context ci.(ci_ind) md id p in
    let ptm := case_motive predctx p in
    annotation_derivation (ej_context Γ predctx) ->
    annotation_derivation (ej_sort (Γ ,,, predctx) (Ast.preturn rawp) p.(preturn) ps) ->
    annotation_derivation (ej_inductive Γ rawc c ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    annotation_derivation (ej_arguments Γ (List.map trans (p.(pparams) ++ indices))
      (p.(pparams) ++ indices) (List.rev (ind_telescope md id p.(puinst)))) ->
    annotation_derivation (ej_branches Γ ci p ps md id ptm 0 id.(ind_ctors) rawbrs brs) ->
    annotation_derivation (ej_sort Γ (trans (case_type predctx p indices c))
      (case_type predctx p indices c) ps) ->
    annotation_derivation (ej_infer Γ (Ast.tCase ci rawp rawc rawbrs)
      (tCase ci p c brs) (case_type predctx p indices c))
| annotate_Fix Γ raw ds n d :
    annotation_derivation (ej_context Γ (fix_context ds)) ->
    annotation_derivation (ej_mfix Γ (fix_context ds) raw ds) ->
    fix_guard Σ Γ ds -> nth_error ds n = Some d -> wf_fixpoint Σ ds ->
    (* The obligations of the block are PCUIC terms computed from the
       annotated definitions, which is why they are checked as annotated
       terms rather than elaborated. *)
    All (on_obligation (typing Σ) Γ)
      (guard_obligations Σ ds) ->
    annotation_derivation (ej_infer Γ (Ast.tFix raw n) (tFix ds n) d.(dtype))
| annotate_CoFix Γ raw ds n d :
    annotation_derivation (ej_context Γ (fix_context ds)) ->
    annotation_derivation (ej_mfix Γ (fix_context ds) raw ds) ->
    cofix_guard Σ Γ ds -> nth_error ds n = Some d -> wf_cofixpoint Σ ds ->
    annotation_derivation (ej_infer Γ (Ast.tCoFix raw n) (tCoFix ds n) d.(dtype))
| annotate_sort Γ rawt t A s :
    annotation_derivation (ej_infer Γ rawt t A) ->
    PCUICDeepNormal.whred Σ Γ A (tSort s) ->
    annotation_derivation (ej_sort Γ rawt t s)
| annotate_product Γ rawt t A na sA sB D C :
    annotation_derivation (ej_infer Γ rawt t A) ->
    PCUICDeepNormal.whred Σ Γ A (tProd na sA sB D C) ->
    annotation_derivation (ej_product Γ rawt t na sA sB D C)
| annotate_inductive Γ rawt t A ind inst args :
    annotation_derivation (ej_infer Γ rawt t A) ->
    PCUICDeepNormal.whred Σ Γ A (tInd ind inst args) ->
    annotation_derivation (ej_inductive Γ rawt t ind inst args)
| annotate_check Γ rawt t inferred expected s
    (hinferred : typing Σ Γ inferred (tSort s))
    (hexpected : typing Σ Γ expected (tSort s)) :
    annotation_derivation (ej_infer Γ rawt t inferred) ->
    conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
      (sq hinferred) (sq hexpected)
      (sort_sorting hinferred)) = true ->
    annotation_derivation (ej_check Γ rawt t expected)
| annotate_arguments_nil Γ :
    annotation_derivation (ej_arguments Γ [] [] [])
| annotate_arguments_ass Γ na s A rawarg rawargs arg args Δ :
    annotation_derivation (ej_check Γ rawarg arg A) ->
    annotation_derivation (ej_arguments Γ rawargs args (subst_telescope [arg] 0 Δ)) ->
    annotation_derivation (ej_arguments Γ (rawarg :: rawargs) (arg :: args) (vass na s A :: Δ))
| annotate_arguments_def Γ na s A b rawargs args Δ :
    annotation_derivation (ej_arguments Γ rawargs args (subst_telescope [b] 0 Δ)) ->
    annotation_derivation (ej_arguments Γ rawargs args (vdef na s b A :: Δ))
| annotate_context_nil Γ : annotation_derivation (ej_context Γ [])
| annotate_context_ass Γ Δ na s A :
    annotation_derivation (ej_context Γ Δ) ->
    annotation_derivation (ej_sort (Γ ,,, Δ) (trans A) A s) ->
    isSortRel s na.(binder_relevance) ->
    annotation_derivation (ej_context Γ (vass na s A :: Δ))
| annotate_context_def Γ Δ na s b A :
    annotation_derivation (ej_context Γ Δ) ->
    annotation_derivation (ej_sort (Γ ,,, Δ) (trans A) A s) ->
    isSortRel s na.(binder_relevance) ->
    annotation_derivation (ej_check (Γ ,,, Δ) (trans b) b A) ->
    annotation_derivation (ej_context Γ (vdef na s b A :: Δ))
| annotate_mfix_nil Γ Ξ : annotation_derivation (ej_mfix Γ Ξ [] [])
| annotate_mfix_cons Γ Ξ raw ds rd d :
    TemplateBasicAst.dname rd = d.(dname) -> TemplateBasicAst.rarg rd = d.(rarg) ->
    annotation_derivation (ej_sort Γ (TemplateBasicAst.dtype rd) d.(dtype) d.(dsort)) ->
    isSortRel d.(dsort) d.(dname).(binder_relevance) ->
    annotation_derivation (ej_sort (Γ ,,, Ξ) (trans (lift0 #|Ξ| d.(dtype)))
      (lift0 #|Ξ| d.(dtype)) d.(dsort)) ->
    annotation_derivation (ej_check (Γ ,,, Ξ) (TemplateBasicAst.dbody rd) d.(dbody)
      (lift0 #|Ξ| d.(dtype))) ->
    annotation_derivation (ej_mfix Γ Ξ raw ds) ->
    annotation_derivation (ej_mfix Γ Ξ (rd :: raw) (d :: ds))
| annotate_branches_nil Γ ci p ps md id ptm n :
    annotation_derivation (ej_branches Γ ci p ps md id ptm n [] [] [])
| annotate_branches_cons Γ ci p ps md id ptm n cd cds rb raw br brs :
    Ast.bcontext rb = List.map decl_name br.(bcontext) ->
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ->
    let cbty := case_branch_type ci.(ci_ind) md id p br ptm n cd in
    annotation_derivation (ej_context Γ cbty.1) ->
    annotation_derivation (ej_check (Γ ,,, cbty.1) (Ast.bbody rb) br.(bbody) cbty.2) ->
    annotation_derivation (ej_sort (Γ ,,, cbty.1) (trans cbty.2) cbty.2 ps) ->
    annotation_derivation (ej_branches Γ ci p ps md id ptm (S n) cds raw brs) ->
    annotation_derivation (ej_branches Γ ci p ps md id ptm n (cd :: cds) (rb :: raw) (br :: brs)).

(** A sorted domain provides the binder judgement, including relevance. *)
Definition recovered_assumption {Γ : context} {na : aname} {A : term} {s : sort}
    (hA : typing Σ Γ A (tSort s)) (hr : isSortRel s na.(binder_relevance)) :
    lift_typing typing Σ Γ (j_vass_s na A s).
Proof.
  split; [exact tt|]. exists s. split; [exact hA|]. constructor; split; [reflexivity|exact hr].
Defined.

Definition recovered_definition {Γ : context} {na : aname} {value A : term} {s : sort}
    (hA : typing Σ Γ A (tSort s)) (hr : isSortRel s na.(binder_relevance))
    (hb : typing Σ Γ value A) :
    lift_typing typing Σ Γ (Judge (Some value) A (Some s) (Some na.(binder_relevance))).
Proof.
  split; [exact hb|]. exists s. split; [exact hA|]. constructor; split; [reflexivity|exact hr].
Defined.

Definition recovered_body {Γ : context} {na : aname} {value A : term} {s : sort}
    (hA : typing Σ Γ A (tSort s)) (hr : isSortRel s na.(binder_relevance))
    (hb : typing Σ Γ value A) :
    lift_typing typing Σ Γ (TermTypRel value A na.(binder_relevance)).
Proof.
  split; [exact hb|]. exists s. split; [exact hA|]. constructor; split; [exact I|exact hr].
Defined.

Lemma recovered_product_codom {Γ na sA sB A B U}
    (ht : typing Σ Γ (tProd na sA sB A B) U) :
  typing Σ (Γ ,, vass na sA A) B (tSort sB).
Proof using Type. clear wfΣ hInj hHeads hNorm hComparison. depind ht; eauto. Qed.
End Bidirectional.
