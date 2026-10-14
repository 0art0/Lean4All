(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Bidirectional annotation recovery

    These are elaboration judgments on unannotated Template syntax. Inference
    constructs a PCUIC term and its type; checking verifies an expected type;
    sorting and product exposure use computational reduction. Casts are checked
    and then removed. Applied global heads are represented by saturated nodes.

    Unlike an annotation oracle, the inference constructors describe which
    recursive checks produce each missing field. The recovery theorem below
    derives typing of the recovered term from these checks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICSubstitution
  PCUICWfUniverses
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICCumulativitySpec PCUICEquality PCUICClosed.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalInjectivity PCUICComputationalNormalComparison.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICSafeConversionView PCUICGlobalTelescopeClosure.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Readback records precisely the permitted changes to the input syntax.
    This is a syntactic adaptation relation, not Template declarative conversion. *)
Inductive template_adaptation : Ast.term -> Ast.term -> Type :=
| adapt_refl t : template_adaptation t t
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
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (hInj : Property1 Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).
Context (normalize : normalization_function (Σ := Σ)) (conversion_budget : nat).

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
    (let _ := conversion_budget in
      conversion_answer (isconv_term_view_normalized (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
        normalize (sq hinferred) (sq hexpected)
        (sort_sorting hinferred)) = true) ->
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
  split; [exact tt|]. exists s. split; [exact hA|]. split; [reflexivity|exact hr].
Defined.

Definition recovered_definition {Γ : context} {na : aname} {value A : term} {s : sort}
    (hA : typing Σ Γ A (tSort s)) (hr : isSortRel s na.(binder_relevance))
    (hb : typing Σ Γ value A) :
    lift_typing typing Σ Γ (Judge (Some value) A (Some s) (Some na.(binder_relevance))).
Proof.
  split; [exact hb|]. exists s. split; [exact hA|]. split; [reflexivity|exact hr].
Defined.

Definition recovered_body {Γ : context} {na : aname} {value A : term} {s : sort}
    (hA : typing Σ Γ A (tSort s)) (hr : isSortRel s na.(binder_relevance))
    (hb : typing Σ Γ value A) :
    lift_typing typing Σ Γ (TermTypRel value A na.(binder_relevance)).
Proof.
  split; [exact hb|]. exists s. split; [exact hA|]. split; [exact I|exact hr].
Defined.

Lemma recovered_product_codom {Γ na sA sB A B U}
    (ht : typing Σ Γ (tProd na sA sB A B) U) :
  typing Σ (Γ ,, vass na sA A) B (tSort sB).
Proof using Type. clear wfΣ hInj hNorm hComparison normalize conversion_budget. depind ht; eauto. Qed.

(** Recovery is PROPOSITIONAL: a derivation's conversion steps are the
    decision procedure's answers, which justify a squashed conversion, so what
    a derivation yields is the typability of the elaborated term rather than a
    derivation one could compute with. *)
Definition recovery_statement (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer Γ _ t A | ej_check Γ _ t A =>
      ∥ wf_local Σ Γ ∥ -> ∥ typing Σ Γ t A ∥
  | ej_sort Γ _ t s => ∥ wf_local Σ Γ ∥ -> ∥ typing Σ Γ t (tSort s) ∥
  | ej_product Γ _ t na sA sB A B => ∥ wf_local Σ Γ ∥ ->
      ∥ typing Σ Γ t (tProd na sA sB A B) *
      lift_typing typing Σ Γ (j_vass_s na A sA) *
      typing Σ (Γ ,, vass na sA A) B (tSort sB) ∥
  | ej_arguments Γ _ args Δ =>
      ∥ wf_local Σ Γ ∥ -> ∥ ctx_inst (typing Σ) Γ args Δ ∥
  | ej_context Γ Δ => ∥ wf_local Σ Γ ∥ -> ∥ wf_local Σ (Γ ,,, Δ) ∥
  | ej_inductive Γ _ t ind inst args =>
      ∥ wf_local Σ Γ ∥ -> ∥ typing Σ Γ t (tInd ind inst args) ∥
  | ej_mfix Γ Ξ _ ds => ∥ wf_local Σ Γ ∥ -> ∥ wf_local Σ (Γ ,,, Ξ) ∥ ->
      ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
      All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) ds ∥
  | ej_branches Γ ci p ps md id ptm n cds _ brs => ∥ wf_local Σ Γ ∥ ->
      ∥ All2i (fun i cd br =>
        eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
        let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
        (wf_local Σ (Γ ,,, cbty.1) *
         (typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 *
          typing Σ (Γ ,,, cbty.1) cbty.2 (tSort ps)))) n cds brs ∥
  end.

(** Every successful bidirectional derivation constructs valid annotations.
    No typing of the elaborated term is supplied to this theorem. *)
Theorem annotation_recovery {j} (h : annotation_derivation j) : recovery_statement j.
Proof.
  induction h; cbn [recovery_statement] in *.
  - intro hw. sq. eapply type_Rel; eassumption.
  - intro hw. sq. now apply type_Sort.
  - intro hw. pose proof (ih1 := IHh1 hw).
    assert (hw' : ∥ wf_local Σ (Γ ,, vass na sA A) ∥).
    { sq. constructor; [exact hw|exact (recovered_assumption ih1 e)]. }
    pose proof (ih2 := IHh2 hw'). sq.
    eapply type_Prod; [exact (recovered_assumption ih1 e)|exact ih2].
  - intro hw. pose proof (ih1 := IHh1 hw).
    assert (hw' : ∥ wf_local Σ (Γ ,, vass na sA A) ∥).
    { sq. constructor; [exact hw|exact (recovered_assumption ih1 e)]. }
    pose proof (ih2 := IHh2 hw'). pose proof (ih3 := IHh3 hw'). sq.
    eapply type_Lambda; [exact (recovered_assumption ih1 e)|exact ih3|exact ih2].
  - intro hw. pose proof (ih1 := IHh1 hw). pose proof (ih2 := IHh2 hw).
    assert (hw' : ∥ wf_local Σ (Γ ,, vdef na sA value A) ∥).
    { sq. constructor; [exact hw|exact (recovered_definition ih1 e ih2)]. }
    pose proof (ih3 := IHh3 hw'). pose proof (ih4 := IHh4 hw'). sq.
    eapply type_LetIn; [exact (recovered_definition ih1 e ih2)|exact ih4|exact ih3].
  - intro hw. pose proof (ih1 := IHh1 hw). pose proof (ih2 := IHh2 hw). sq.
    destruct ih1 as [[hf hA] hB]. eapply type_App; eauto.
  - intro hw. exact (IHh2 hw).
  - intro hw. sq. eapply type_Const; eassumption.
  - intro hw. pose proof (ih := IHh hw). sq.
    eapply type_Ind; [exact hw|eassumption|eassumption|exact ih].
  - intro hw. pose proof (ih := IHh hw). sq.
    eapply type_Construct; [exact hw|eassumption|eassumption|exact ih].
  - intro hw. pose proof (ih1 := IHh1 hw). pose proof (ih2 := IHh2 hw).
    pose proof (ih3 := IHh3 hw). sq.
    eapply type_Proj;
      [eassumption|eassumption|exact ih1|eassumption|exact ih2|exact ih3|eassumption].
  - intro hw. pose proof (hw' := IHh1 hw).
    pose proof (ih2 := IHh2 hw'). pose proof (ih3 := IHh3 hw'). sq.
    assert (ht : typing Σ (Γ ,,, Δ) (tInd ind inst args) T).
    { eapply type_Ind; [exact hw'|eassumption|eassumption|exact ih2]. }
    exact (type_annotated_lambda (wfΣ := wfΣ) ht ih3).1.
  - intro hw. pose proof (hw' := IHh1 hw).
    pose proof (ih2 := IHh2 hw'). pose proof (ih3 := IHh3 hw'). sq.
    assert (ht : typing Σ (Γ ,,, Δ) (tConstruct ind k inst args) T).
    { eapply type_Construct; [exact hw'|eassumption|eassumption|exact ih2]. }
    exact (type_annotated_lambda (wfΣ := wfΣ) ht ih3).1.
  - intro hw. pose proof (ih2 := IHh2 hw). pose proof (ih3 := IHh3 ih2).
    pose proof (ih4 := IHh4 hw). pose proof (ih5 := IHh5 hw).
    pose proof (ih6 := IHh6 hw). pose proof (ih7 := IHh7 hw). sq.
    eapply type_Case; [eassumption|exact ih3|exact ih4| | |exact ih7].
    + destruct c0. constructor; try eassumption.
    + constructor; [eassumption|exact ih6].
  - intro hw. pose proof (ih1 := IHh1 hw). pose proof (ih2 := IHh2 hw ih1). sq.
    destruct ih2 as [ht hb]. eapply type_Fix; eassumption.
  - intro hw. pose proof (ih1 := IHh1 hw). pose proof (ih2 := IHh2 hw ih1). sq.
    destruct ih2 as [ht hb]. eapply type_CoFix; eassumption.
  - intro hw. pose proof (ht := IHh hw). sq.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [sA hA].
    destruct (ComputationalComparison.comp_whred_comparison_sound wfΣ hInj w hA) as [hs hc].
    eapply type_Cumul; [exact ht|exact hs|exact hc].
  - intro hw. pose proof (ht := IHh hw). sq.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s hA].
    destruct (ComputationalComparison.comp_whred_comparison_sound wfΣ hInj w hA) as [hp hc].
    split.
    + split.
      * eapply type_Cumul; [exact ht|exact hp|exact hc].
      * exact (annotated_prod_decl hp).
    + exact (recovered_product_codom hp).
  - intro hw. pose proof (ht := IHh hw). sq.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s hA].
    destruct (ComputationalComparison.comp_whred_comparison_sound wfΣ hInj w hA) as [hi hc].
    eapply type_Cumul; [exact ht|exact hi|exact hc].
  - intro hw. pose proof (ih := IHh hw).
    pose proof (hc := (isconv_term_view_normalized_iff (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize (sq hinferred) (sq hexpected)
      (sort_sorting hinferred)).1 e).
    sq. eapply type_Cumul; [exact ih|exact hexpected|exact hc].
  - intro hw. sq. constructor.
  - intro hw. pose proof (ih1 := IHh1 hw). pose proof (ih2 := IHh2 hw). sq.
    constructor; [exact ih1|exact ih2].
  - intro hw. pose proof (ih := IHh hw). sq. constructor. exact ih.
  - intro hw. exact hw.
  - intro hw. pose proof (ih1 := IHh1 hw). pose proof (ih2 := IHh2 ih1). sq.
    change (wf_local Σ ((Γ ,,, Δ) ,, vass na s A)).
    constructor; [exact ih1|exact (recovered_assumption ih2 e)].
  - intro hw. pose proof (ih1 := IHh1 hw). pose proof (ih2 := IHh2 ih1).
    pose proof (ih3 := IHh3 ih1). sq.
    change (wf_local Σ ((Γ ,,, Δ) ,, vdef na s b A)).
    constructor; [exact ih1|exact (recovered_definition ih2 e ih3)].
  - intros hw hw'. sq. split; constructor.
  - intros hw hw'. pose proof (ih1 := IHh1 hw). pose proof (ih2 := IHh2 hw').
    pose proof (ih3 := IHh3 hw'). pose proof (ih4 := IHh4 hw hw'). sq.
    destruct ih4 as [ht hb]. split.
    + constructor; [exact (recovered_assumption ih1 e1)|exact ht].
    + constructor; [exact (recovered_body ih2 e1 ih3)|exact hb].
  - intro hw. sq. constructor.
  - intro hw. pose proof (ih1 := IHh1 hw). pose proof (ih2 := IHh2 ih1).
    pose proof (ih3 := IHh3 ih1). pose proof (ih4 := IHh4 hw). sq.
    constructor; [|exact ih4].
    split; [assumption|]. split; [exact ih1|]. split; [exact ih2|exact ih3].
Qed.

Definition trans_definition (d : def sort term) : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := d.(dname); TemplateBasicAst.dtype := trans d.(dtype);
     TemplateBasicAst.dbody := trans d.(dbody); TemplateBasicAst.rarg := d.(rarg) |}.

Definition trans_branch (br : branch term) : Ast.branch Ast.term :=
  {| Ast.bcontext := List.map decl_name br.(bcontext); Ast.bbody := trans br.(bbody) |}.
Definition branch_adaptation (rb br : Ast.branch Ast.term) :=
  (Ast.bcontext rb = Ast.bcontext br) * template_adaptation (Ast.bbody rb) (Ast.bbody br).

Definition definition_adaptation (rd : TemplateBasicAst.def Ast.term) (d : TemplateBasicAst.def Ast.term) :=
  (TemplateBasicAst.dname rd = TemplateBasicAst.dname d) *
  ((TemplateBasicAst.rarg rd = TemplateBasicAst.rarg d) *
   (template_adaptation (TemplateBasicAst.dtype rd) (TemplateBasicAst.dtype d) *
    template_adaptation (TemplateBasicAst.dbody rd) (TemplateBasicAst.dbody d))).

Definition readback_statement (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer _ raw t _ | ej_check _ raw t _ | ej_sort _ raw t _
  | ej_product _ raw t _ _ _ _ _ | ej_inductive _ raw t _ _ _ =>
      template_adaptation raw (trans t)
  | ej_arguments _ raw args _ => All2 template_adaptation raw (List.map trans args)
  | ej_context _ _ => unit
  | ej_mfix _ _ raw ds => All2 definition_adaptation raw (List.map trans_definition ds)
  | ej_branches _ _ _ _ _ _ _ _ _ raw brs => All2 branch_adaptation raw (List.map trans_branch brs)
  end.

Theorem annotation_readback {j} (h : annotation_derivation j) : readback_statement j.
Proof.
  induction h; cbn [readback_statement trans] in *.
  - constructor.
  - constructor.
  - now apply adapt_prod.
  - now apply adapt_lambda.
  - now apply adapt_let.
  - apply adapt_apps; [exact IHh1|]. constructor; [exact IHh2|constructor].
  - now apply adapt_cast.
  - constructor.
  - apply adapt_apps; [constructor|exact IHh].
  - apply adapt_apps; [constructor|exact IHh].
  - now apply adapt_proj.
  - apply adapt_ind_eta. eapply declared_inductive_telescope_closed; eassumption.
  - apply adapt_construct_eta. eapply declared_constructor_telescope_closed; eassumption.
  - apply adapt_case; [exact e|exact e0|exact IHh1|exact IHh3|exact IHh4|exact IHh6].
  - now apply adapt_fix.
  - now apply adapt_cofix.
  - exact IHh.
  - exact IHh.
  - exact IHh.
  - exact IHh.
  - constructor.
  - now constructor.
  - exact IHh.
  - exact tt.
  - exact tt.
  - exact tt.
  - constructor.
  - constructor; [|exact IHh4].
    split; [exact e|]. split; [exact e0|]. split; [exact IHh1|exact IHh3].
  - constructor.
  - constructor; [|exact IHh4]. split; [exact e|exact IHh2].
Qed.

(** Recovery includes both typing and a trace of the authorized input changes.
    The typing is propositional, the trace is not: the trace is about syntax
    and the typing comes out of the decision procedure. *)
Definition recover_annotations {Γ rawt t A}
    (hw : ∥ wf_local Σ Γ ∥) (h : annotation_derivation (ej_infer Γ rawt t A)) :
    { annotated : term &
      ∥ typing Σ Γ annotated A * template_adaptation rawt (trans annotated) ∥ } :=
  existT _ t (map_squash (fun ht => (ht, annotation_readback h))
    (annotation_recovery h hw)).

(** A translation also records the sort its type lives at, which a derivation
    does not carry, so the caller supplies it. *)
Definition recover_for_conversion {Γ rawt t A s}
    (hw : ∥ wf_local Σ Γ ∥) (hA : ∥ typing Σ Γ A (tSort s) ∥)
    (h : annotation_derivation (ej_infer Γ rawt t A)) :
    { view : Ast.term & typed_translation Γ A view * template_adaptation rawt view } :=
  existT _ (trans t)
    (translate_typed_sq (annotation_recovery h hw) hA, annotation_readback h).

Definition recover_inferred_annotations {Γ rawt t A}
    (hw : ∥ wf_local Σ Γ ∥) (h : annotation_derivation (ej_infer Γ rawt t A)) :
    { annotated : term & ∥ typing Σ Γ annotated A ∥ } :=
  existT _ t (annotation_recovery h hw).

Definition recover_checked_annotations {Γ rawt t A}
    (hw : ∥ wf_local Σ Γ ∥) (h : annotation_derivation (ej_check Γ rawt t A)) :
    { annotated : term & ∥ typing Σ Γ annotated A ∥ } :=
  existT _ t (annotation_recovery h hw).
End Bidirectional.
