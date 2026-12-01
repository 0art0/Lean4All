(* Distributed under the terms of the MIT license. *)
(** Computational deep normalization for the fully annotated syntax.

    The relation uses annotations, declarations, and recursively computed
    forms. Typing and declarative conversion are external premises of its
    correctness theorems. Proof erasure computes [nfProof] from the proposition
    form without inspecting the proof term.

    Certified normalization judgments are defined in
    [PCUICNormalCertificate], under [TypingCertificates]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality PCUICCumulativitySpec
  PCUICCases PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Export PCUICNormalForms.
From MetaRocq.PCUIC.Conversion Require Export PCUICNormalSyntax.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Structural information for a case. Context and argument well-formedness are
    checked by the recursive context, telescope and branch normalizations. *)
Record normal_case_constraints {cf : checker_flags} (Σ : global_env_ext)
    (ci : case_info) (p : predicate term) (ps : sort)
    (mdecl : mutual_inductive_body) (idecl : one_inductive_body) : Type := {
  ncc_npars : mdecl.(ind_npars) = ci.(ci_npar);
  ncc_predicate : wf_predicate mdecl idecl p;
  ncc_instance : consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst);
  ncc_context : eq_context_upto_names p.(pcontext)
    (ind_predicate_context ci.(ci_ind) mdecl idecl);
  ncc_elimination : is_allowed_ind_elimination idecl.(ind_kelim) ps;
  ncc_relevance : isSortRel ps ci.(ci_relevance);
  ncc_not_cofinite : isCoFinite mdecl.(ind_finite) = false;
  ncc_no_eta : eta_record idecl = false;
  ncc_sort : p.(psort) = ps
}.

(** The irrelevant guard contains only declaration and shape constraints.
    Its two tested types are computed below and normalized by the rules, AT
    THE PREDICATE'S SORT: the record stores no sort of its own.  A sort the
    rules were free to choose would be a sort nothing relates to a typing of
    the two tested types, and the guard's conversion is then unobtainable from
    the two normalizations, since a derivation of this relation carries no
    typing.  The predicate's sort is the one the case node's own typing gives
    both types, the left by weakening of the result type's sorting and the
    right as a premise of [case_branch_typing], so at that sort the two
    normalizations plus comparison soundness DISCHARGE the guard. *)
Record irrelevant_case_data {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (ci : case_info) (p : predicate term) (c : term)
    (brs : list (branch term)) : Type := {
  ic_mdecl : mutual_inductive_body;
  ic_idecl : one_inductive_body;
  ic_cdecl : constructor_body;
  ic_branch : branch term;
  ic_declared : declared_inductive Σ ci.(ci_ind) ic_mdecl ic_idecl;
  ic_relevance : ic_idecl.(ind_relevance) = Irrelevant;
  ic_elimination : forall s, is_allowed_ind_elimination ic_idecl.(ind_kelim) s;
  ic_one_constructor : ic_idecl.(ind_ctors) = [ic_cdecl];
  ic_one_branch : brs = [ic_branch];
  ic_constraints : normal_case_constraints Σ ci p p.(psort) ic_mdecl ic_idecl;
  ic_branch_context : eq_context_upto_names ic_branch.(bcontext)
    (cstr_branch_context ci.(ci_ind) ic_mdecl ic_cdecl)
}.

Arguments ic_mdecl {cf Σ Γ ci p c brs} _.
Arguments ic_idecl {cf Σ Γ ci p c brs} _.
Arguments ic_cdecl {cf Σ Γ ci p c brs} _.
Arguments ic_branch {cf Σ Γ ci p c brs} _.
Arguments ic_declared {cf Σ Γ ci p c brs} _.
Arguments ic_relevance {cf Σ Γ ci p c brs} _.
Arguments ic_elimination {cf Σ Γ ci p c brs} _.
Arguments ic_one_constructor {cf Σ Γ ci p c brs} _.
Arguments ic_one_branch {cf Σ Γ ci p c brs} _.
Arguments ic_constraints {cf Σ Γ ci p c brs} _.
Arguments ic_branch_context {cf Σ Γ ci p c brs} _.

Section IrrelevantCase.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}
  {ci : case_info} {p : predicate term} {c : term}
  {brs : list (branch term)}.
Context (d : irrelevant_case_data Σ Γ ci p c brs).

Definition ic_context :=
  Γ ,,, (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
    d.(ic_branch) d.(ic_cdecl)).1.
Definition ic_left := case_comparison_left ci d.(ic_mdecl) d.(ic_idecl) p
  d.(ic_branch) d.(ic_cdecl) p.(pindices) c.
Definition ic_right := (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
  d.(ic_branch) d.(ic_cdecl)).2.
Definition ic_reduct :=
  let cbty := case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
    d.(ic_branch) d.(ic_cdecl) in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let arguments := List.rev (make_projections ci_br c p.(pparams) p.(pindices)
    p.(puinst) p.(pcontext)
    (cstr_branch_context ci.(ci_ind) d.(ic_mdecl) d.(ic_cdecl))
    cbty.1 cbty.1) in
  iota_red 0 p arguments d.(ic_branch).
End IrrelevantCase.

(** Keep the computational and certified namespaces as aliases of the
    shared judgment syntax, including its eliminators and discrimination laws. *)
Include PCUICNormalSyntax.NormalizationJudgments.

(** The instance comparison of [dn_iota]: the scrutinee's instance against
    the predicate's.  A block without a movable variance compares the whole
    instances, as before; a block with [ind_var = Some v] compares them up
    to its irrelevant levels (TO_REVIEW note 141). *)
Definition iota_instance_eqb {cf : checker_flags} (Σ : global_env_ext)
    (i : inductive) (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
    (u u' : Instance.t) : bool :=
  match ind_var i mdecl idecl with
  | Some v => normal_form_eqb Σ (masked_instance v u) (masked_instance v u')
  | None => normal_form_eqb Σ (normal_instance u) (normal_instance u')
  end.

Lemma masked_instance_eqb_of_normal {cf : checker_flags} (Σ : global_env_ext) v u u' :
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  normal_form_eqb Σ (masked_instance v u) (masked_instance v u') = true.
Proof.
  induction u as [|l u ih] in v, u' |- *; destruct u' as [|l' u']; cbn;
    try discriminate; [reflexivity|].
  intro h. apply andb_true_iff in h as [hl hu].
  destruct v as [|[] v]; cbn; rewrite ?hl; cbn; now apply ih.
Qed.

Lemma iota_instance_eqb_of_normal {cf : checker_flags} (Σ : global_env_ext) i mdecl idecl u u' :
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  iota_instance_eqb Σ i mdecl idecl u u' = true.
Proof.
  unfold iota_instance_eqb. destruct ind_var; [apply masked_instance_eqb_of_normal|trivial].
Qed.

Section Derivations.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

(** The operational layer uses the annotations on the node.  The matches
    generated by irrelevant iota read their annotations from the declared
    constructor telescope. *)
Inductive normal_derivation : normalization_judgment -> Type :=
| dn_beta Γ na sA sB A B na' sA' sB' A' B' b a :
    normal_derivation (nj_step Γ
      (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a}))
| dn_zeta Γ na sB b B t T :
    normal_derivation (nj_step Γ (tLetIn na sB b B t T) (t{0 := b}))
| dn_rel Γ i body :
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    normal_derivation (nj_step Γ (tRel i) (lift0 (S i) body))
| dn_delta Γ c decl body u :
    declared_constant Σ c decl -> decl.(cst_body) = Some body ->
    normal_derivation (nj_step Γ (tConst c u) body@[u])
(* The scrutinee's indices are quantified rather than read off the
   predicate, exactly as [conv_iota_rel] quantifies them.  Demanding
   [p.(pindices)] here made the operational rule ask for more than the
   declarative one, so a conversion that fires iota could not produce the
   step that the normalizer takes. *)
| dn_iota Γ ci k u args p brs br mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->
    nth_error brs k = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    (* The scrutinee records its own universe instance and the predicate records
       the one the branches are read at.  [type_Case] and [type_Construct] make
       the two COMPARABLE, never identical, and the reduct is typable at the
       node's type only because they are: see
       [PCUICComputationalReductionTyping.iota_reduct_typing_checked_instance],
       whose hypothesis this is.  For a block with [ind_var = Some v] the
       two are compared up to the irrelevant levels, since the scrutinee
       may have been built at another instance of the block (TO_REVIEW
       notes 132.5 and 141). *)
    iota_instance_eqb Σ ci.(ci_ind) mdecl idecl u p.(puinst) = true ->
    normal_derivation (nj_step Γ
      (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
      (iota_red ci.(ci_npar) p args br))
| dn_iota_irrel Γ ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) nl nr nparams :
    normal_derivation (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
    normal_derivation (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
    normal_case_guard Σ (ic_cdecl d) nl nr = true ->
    (* The parameter forms, as [dn_whne_case_irrel] carries them. *)
    normal_derivation (nj_args Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams) ->
    normal_derivation (nj_step Γ (tCase ci p c brs) (ic_reduct d))
| dn_cofix_proj Γ p u pars s mfix idx args narg fn :
    unfold_cofix mfix idx = Some (narg, fn) ->
    normal_derivation (nj_step Γ
      (tProj p u pars s (mkApps (tCoFix mfix idx) args))
      (tProj p u pars s (mkApps fn args)))
| dn_proj Γ p u pars s args u' arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    (* As at iota: the projection node records one instance and the constructor
       under it another, and typing makes them comparable, which is what types
       the projected argument at the node's field type. *)
    normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
    normal_derivation (nj_step Γ
      (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg)
| dn_fix Γ mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg (map aa_arg args) = true ->
    nth_error args narg = Some a ->
    isSortRel a.(aa_sdom) Relevant ->
    normal_derivation (nj_step Γ
      (mkApps (tFix mfix idx) args) (mkApps fn args))
| dn_fix_arg Γ mfix idx pre a suffix a' narg fn :
    unfold_fix mfix idx = Some (narg, fn) ->
    #|pre| = narg -> isSortRel a.(aa_sdom) Relevant ->
    normal_derivation (nj_step Γ a.(aa_arg) a') ->
    normal_derivation (nj_step Γ
      (mkApps (tFix mfix idx) (pre ++ a :: suffix))
      (mkApps (tFix mfix idx)
        (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
          a.(aa_dom) a.(aa_cod) a' :: suffix)))
(** Lean's quotient reductions, as [conv_quot_lift] and [conv_quot_ind]
    with no further nodes: the redex is the eliminator applied to the nodes
    its schema binds, the application congruence below carries further nodes.
    The node of the [Quot.mk] element is relevant, as the fixpoint rules ask
    of the matched node, and the node of the reduct is read off the schema.
    At [Quot.lift] the stored codomain of the node [a] of [Quot.mk r a] is
    not propositional, as [conv_quot_lift] asks. *)
| dn_quot_lift Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    isSortRel n6.(aa_sdom) Relevant ->
    Sort.is_propositional mk3.(aa_scod) = false ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    normal_derivation (nj_step Γ
      (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
      (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)))
| dn_quot_lift_arg Γ lift u decl n1 n2 n3 n4 n5 n6 q' :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    isSortRel n6.(aa_sdom) Relevant ->
    normal_derivation (nj_step Γ n6.(aa_arg) q') ->
    normal_derivation (nj_step Γ
      (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
      (mkApps (tConst lift u)
        [n1; n2; n3; n4; n5; mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod)
          n6.(aa_dom) n6.(aa_cod) q']))
| dn_quot_ind Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B :
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    principal_annotsb decl'.(cst_type)@[u'] [mk1; mk2; mk3] = true ->
    isSortRel n5.(aa_sdom) Relevant ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    normal_derivation (nj_step Γ
      (mkApps (tConst ind u) [n1; n2; n3; n4; n5])
      (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)))
| dn_quot_ind_arg Γ ind u decl n1 n2 n3 n4 n5 q' :
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    isSortRel n5.(aa_sdom) Relevant ->
    normal_derivation (nj_step Γ n5.(aa_arg) q') ->
    normal_derivation (nj_step Γ
      (mkApps (tConst ind u) [n1; n2; n3; n4; n5])
      (mkApps (tConst ind u)
        [n1; n2; n3; n4; mk_app_annot n5.(aa_name) n5.(aa_sdom) n5.(aa_scod)
          n5.(aa_dom) n5.(aa_cod) q']))
| dn_step_app Γ na sA sB A B f f' a :
    normal_derivation (nj_step Γ f f') ->
    normal_derivation (nj_step Γ (tApp na sA sB A B f a)
      (tApp na sA sB A B f' a))
| dn_step_case Γ ci p c c' brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->
    normal_derivation (nj_step Γ c c') ->
    normal_derivation (nj_step Γ (tCase ci p c brs) (tCase ci p c' brs))
| dn_step_proj Γ p u pars s c c' :
    normal_derivation (nj_step Γ c c') ->
    normal_derivation (nj_step Γ (tProj p u pars s c) (tProj p u pars s c'))
| dn_red_refl Γ t : normal_derivation (nj_red Γ t t)
| dn_red_step Γ t u v :
    normal_derivation (nj_step Γ t u) -> normal_derivation (nj_red Γ u v) ->
    normal_derivation (nj_red Γ t v)
| dn_whne_rel Γ i :
    option_map decl_body (nth_error Γ i) = Some None ->
    normal_derivation (nj_whne Γ (tRel i))
| dn_whne_const Γ c u decl :
    declared_constant Σ c decl -> decl.(cst_body) = None ->
    normal_derivation (nj_whne Γ (tConst c u))
| dn_whne_app Γ na sA sB A B f a :
    normal_derivation (nj_whne Γ f) -> isFixApp f = false ->
    quot_eliminator_headb Σ f = false ->
    normal_derivation (nj_whne Γ (tApp na sA sB A B f a))
| dn_whne_case Γ ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant -> normal_derivation (nj_whne Γ c) ->
    normal_derivation (nj_whne Γ (tCase ci p c brs))
| dn_whne_case_irrel Γ ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) nl nr nparams :
    normal_derivation (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
    normal_derivation (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
    normal_case_guard Σ (ic_cdecl d) nl nr = false ->
    (* The parameter forms, as [dn_neutral_case_irrel] carries them: they
       relate the branch contexts of two matches of equal erasure. *)
    normal_derivation (nj_args Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams) ->
    normal_derivation (nj_whne Γ (tCase ci p c brs))
| dn_whne_case_empty Γ ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant ->
    idecl.(ind_ctors) = [] -> brs = [] ->
    normal_derivation (nj_whne Γ (tCase ci p c brs))
| dn_whne_proj Γ p u pars s c :
    normal_derivation (nj_whne Γ c) ->
    normal_derivation (nj_whne Γ (tProj p u pars s c))
| dn_whne_fix_undef Γ mfix idx :
    unfold_fix mfix idx = None -> normal_derivation (nj_whne Γ (tFix mfix idx))
| dn_whne_fix_short Γ mfix idx args narg fn :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error (map aa_arg args) narg = None ->
    normal_derivation (nj_whne Γ (mkApps (tFix mfix idx) args))
| dn_whne_fix_stuck Γ mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error (map aa_arg args) narg = Some a ->
    normal_derivation (nj_whne Γ a) ->
    normal_derivation (nj_whne Γ (mkApps (tFix mfix idx) args))
| dn_whne_fix_irrel Γ mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a -> isSortRel a.(aa_sdom) Irrelevant ->
    normal_derivation (nj_whne Γ (mkApps (tFix mfix idx) args))
(** An eliminator applied to all the nodes its schema binds is stuck when the
    node the reductions match on is neutral but not a [Quot.mk] spine, or is
    irrelevant; a [Quot.mk] spine is itself neutral. *)
| dn_whne_quot_lift_stuck Γ lift u decl n1 n2 n3 n4 n5 n6 :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    normal_derivation (nj_whne Γ n6.(aa_arg)) ->
    quot_mk_spineb Σ n6.(aa_arg) = false ->
    normal_derivation (nj_whne Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]))
| dn_whne_quot_lift_irrel Γ lift u decl n1 n2 n3 n4 n5 n6 :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    isSortRel n6.(aa_sdom) Irrelevant ->
    normal_derivation (nj_whne Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]))
| dn_whne_quot_ind_stuck Γ ind u decl n1 n2 n3 n4 n5 :
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    normal_derivation (nj_whne Γ n5.(aa_arg)) ->
    quot_mk_principal_spineb Σ n5.(aa_arg) = false ->
    normal_derivation (nj_whne Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]))
| dn_whne_quot_ind_irrel Γ ind u decl n1 n2 n3 n4 n5 :
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    isSortRel n5.(aa_sdom) Irrelevant ->
    normal_derivation (nj_whne Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]))
| dn_whnf_ne Γ t : normal_derivation (nj_whne Γ t) -> normal_derivation (nj_whnf Γ t)
| dn_whnf_sort Γ s : normal_derivation (nj_whnf Γ (tSort s))
| dn_whnf_prod Γ na sA sB A B : normal_derivation (nj_whnf Γ (tProd na sA sB A B))
| dn_whnf_lambda Γ na sA sB A B t :
    normal_derivation (nj_whnf Γ (tLambda na sA sB A B t))
| dn_whnf_ind Γ i u args : normal_derivation (nj_whnf Γ (tInd i u args))
| dn_whnf_construct Γ i k u args :
    normal_derivation (nj_whnf Γ (tConstruct i k u args))
| dn_whnf_cofix Γ mfix idx : normal_derivation (nj_whnf Γ (tCoFix mfix idx))
| dn_whnf_prim Γ p : normal_derivation (nj_whnf Γ (tPrim p))
| dn_whnf_cofix_app Γ mfix idx args :
    normal_derivation (nj_whnf Γ (mkApps (tCoFix mfix idx) args))
| dn_red_type Γ A A' s :
    normal_derivation (nj_red Γ A A') -> normal_derivation (nj_whnf Γ A') ->
    normal_derivation (nj_red_type Γ A A' s)
| dn_red_term Γ t t' A s :
    normal_derivation (nj_red Γ t t') -> normal_derivation (nj_whnf Γ t') ->
    normal_derivation (nj_red_term Γ t t' A s)

(** Deep type normalization first exposes a weak-head representative and then
    recursively normalizes the components prescribed by its shape. *)
| dn_type_red Γ A A' nA s :
    normal_derivation (nj_red_type Γ A A' s) ->
    normal_derivation (nj_type_whnf Γ A' nA s) ->
    normal_derivation (nj_type Γ A nA s)
| dn_type_sort Γ s S :
    wf_sort Σ s -> wf_sort Σ S ->
    normal_sort_eqb Σ S (Sort.super s) = true ->
    normal_derivation (nj_type_whnf Γ (tSort s) (nfSort s) S)
| dn_type_prod Γ na sA sB A B S nA nB :
    wf_sort Σ S -> isSortRel sA na.(binder_relevance) ->
    normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
    normal_derivation (nj_type Γ A nA sA) ->
    normal_derivation (nj_type (Γ ,, vass na sA A) B nB sB) ->
    normal_derivation (nj_type_whnf Γ (tProd na sA sB A B)
      (nfProd na.(binder_relevance) sA sB nA nB) S)
| dn_type_ind Γ i u args mdecl idecl S nargs :
    declared_inductive Σ i mdecl idecl ->
    ind_var i mdecl idecl = None ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> wf_sort Σ S ->
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ->
    normal_derivation (nj_args Γ args
      (List.rev (ind_telescope mdecl idecl u)) nargs) ->
    normal_derivation (nj_type_whnf Γ (tInd i u args)
      (nfInd i (normal_instance u) nargs) S)
(* A node of a variance block with movable arguments: irrelevant instance
   positions are masked and a sort argument is recorded as a type
   (TO_REVIEW note 127). *)
| dn_type_indV Γ i u args mdecl idecl v S nargs :
    declared_inductive Σ i mdecl idecl ->
    ind_var i mdecl idecl = Some v ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> wf_sort Σ S ->
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ->
    normal_derivation (nj_args Γ args
      (List.rev (ind_telescope mdecl idecl u)) nargs) ->
    normal_derivation (nj_type_whnf Γ (tInd i u args)
      (nfIndV i idecl.(ind_sort)@[u] (masked_instance v u)
        (el_args u (ind_declared_telescope mdecl idecl) nargs)) S)
| dn_type_neutral Γ A nA s A' nA' S :
    wf_sort Σ s ->
    (* The neutral stands at an inferred type [A'] of sort [S] whose normal
       form is the sort [s] up to lifts, as at [dn_normal_neutral]. *)
    normal_derivation (nj_type Γ A' nA' S) ->
    normal_derivation (nj_whne Γ A) ->
    normal_derivation (nj_neutral Γ A nA A' S) ->
    normal_type_el_eqb Σ (Sort.super s) (nfSort s) S nA' = true ->
    normal_derivation (nj_type_whnf Γ A nA s)
| dn_normal_red Γ t t' A A' n nA s :
    normal_derivation (nj_red_type Γ A A' s) ->
    normal_derivation (nj_red_term Γ t t' A' s) ->
    normal_derivation (nj_normal_whnf Γ t' n A' nA s) ->
    Sort.is_sprop s = false ->
    normal_derivation (nj_normal Γ t n A nA s)
| dn_normal_proof Γ t A nA :
    normal_derivation (nj_type Γ A nA sSProp) ->
    normal_derivation (nj_normal Γ t (nfProof nA) A nA sSProp)
| dn_normal_sort Γ s S U :
    wf_sort Σ s ->
    normal_derivation (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
    normal_sort_eqb Σ S (Sort.super s) = true ->
    normal_derivation (nj_normal_whnf Γ (tSort s) (nfSort s)
      (tSort S) (nfSort S) U)
| dn_normal_prod Γ na sA sB A B S U nA nB :
    isSortRel sA na.(binder_relevance) ->
    normal_derivation (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
    normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
    normal_derivation (nj_type Γ A nA sA) ->
    normal_derivation (nj_type (Γ ,, vass na sA A) B nB sB) ->
    normal_derivation (nj_normal_whnf Γ (tProd na sA sB A B)
      (nfProd na.(binder_relevance) sA sB nA nB)
      (tSort S) (nfSort S) U)
| dn_normal_fun Γ na sA sB f A B S nA nB nf :
    normal_derivation (nj_whnf Γ f) ->
    wf_sort Σ S -> isSortRel sA na.(binder_relevance) ->
    normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
    normal_derivation (nj_type Γ A nA sA) ->
    normal_derivation (nj_type (Γ ,, vass na sA A) B nB sB) ->
    normal_derivation (nj_normal (Γ ,, vass na sA A)
      (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
      nf B nB sB) ->
    normal_derivation (nj_normal_whnf Γ f
      (nfLambda na.(binder_relevance) sA sB nA nB nf)
      (tProd na sA sB A B)
      (nfProd na.(binder_relevance) sA sB nA nB) S)
| dn_normal_ind Γ i u args mdecl idecl S U nargs :
    declared_inductive Σ i mdecl idecl ->
    ind_var i mdecl idecl = None ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    normal_derivation (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ->
    normal_derivation (nj_args Γ args
      (List.rev (ind_telescope mdecl idecl u)) nargs) ->
    normal_derivation (nj_normal_whnf Γ (tInd i u args)
      (nfInd i (normal_instance u) nargs) (tSort S) (nfSort S) U)
(* A node of a variance block with movable arguments: irrelevant instance
   positions are masked and a sort argument is recorded as a type
   (TO_REVIEW note 127). *)
| dn_normal_indV Γ i u args mdecl idecl v S U nargs :
    declared_inductive Σ i mdecl idecl ->
    ind_var i mdecl idecl = Some v ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    normal_derivation (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ->
    normal_derivation (nj_args Γ args
      (List.rev (ind_telescope mdecl idecl u)) nargs) ->
    normal_derivation (nj_normal_whnf Γ (tInd i u args)
      (nfIndV i idecl.(ind_sort)@[u] (masked_instance v u)
        (el_args u (ind_declared_telescope mdecl idecl) nargs)) (tSort S) (nfSort S) U)
| dn_normal_construct Γ i k u args mdecl idecl cdecl v params
    nI s nargs nT sT :
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    eta_record idecl = false ->
    ind_var i mdecl idecl = None ->
    normal_derivation (nj_type_whnf Γ (tInd i v params) nI s) ->
    normal_derivation (nj_args Γ args
      (List.rev (cstr_telescope i mdecl cdecl u)) nargs) ->
    normal_derivation (nj_type Γ (cstr_node_type i mdecl cdecl u args) nT sT) ->
    normal_form_eqb Σ nI nT = true ->
    (* The stored type and the computed one have equal forms, so their sorts
       compare. *)
    normal_sort_eqb Σ s sT = true ->
    normal_derivation (nj_normal_whnf Γ (tConstruct i k u args)
      (nfConstruct i k (normal_instance u) nargs) (tInd i v params) nI s)
(* A constructor of a variance block with movable arguments: its type and
   the computed one are two nodes of the block, compared up to lifts; the
   irrelevant instance positions are masked and a sort parameter is recorded
   as a type (TO_REVIEW note 132). *)
| dn_normal_constructV Γ i k u args mdecl idecl cdecl vr v params
    nI s nargs nT sT :
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    eta_record idecl = false ->
    ind_var i mdecl idecl = Some vr ->
    normal_derivation (nj_type_whnf Γ (tInd i v params) nI s) ->
    normal_derivation (nj_args Γ args
      (List.rev (cstr_telescope i mdecl cdecl u)) nargs) ->
    normal_derivation (nj_type Γ (cstr_node_type i mdecl cdecl u args) nT sT) ->
    normal_type_el_eqb Σ s nI sT nT = true ->
    normal_derivation (nj_normal_whnf Γ (tConstruct i k u args)
      (nfConstruct i k (ctor_mask vr u)
        (nfCons (nfEl sT nT) (nf_skipn mdecl.(ind_npars) nargs))) (tInd i v params) nI s)
(* Eta for a record, and the criterion is that the inductive IS a record,
   not that it declares a projection: a record with no fields declares none,
   and its expansion is the constructor applied to the parameters alone. *)
| dn_normal_prim_int Γ i c nA s :
    primitive_constant Σ primInt = Some c ->
    normal_derivation (nj_type_whnf Γ (prim_type (primInt; primIntModel i) c) nA s) ->
    normal_derivation (nj_normal_whnf Γ (tPrim (primInt; primIntModel i))
      (nfPrimInt i) (prim_type (primInt; primIntModel i) c) nA s)
| dn_normal_prim_float Γ f c nA s :
    primitive_constant Σ primFloat = Some c ->
    normal_derivation (nj_type_whnf Γ (prim_type (primFloat; primFloatModel f) c) nA s) ->
    normal_derivation (nj_normal_whnf Γ (tPrim (primFloat; primFloatModel f))
      (nfPrimFloat f) (prim_type (primFloat; primFloatModel f) c) nA s)
| dn_normal_prim_string Γ st c nA s :
    primitive_constant Σ primString = Some c ->
    normal_derivation (nj_type_whnf Γ (prim_type (primString; primStringModel st) c) nA s) ->
    normal_derivation (nj_normal_whnf Γ (tPrim (primString; primStringModel st))
      (nfPrimString st) (prim_type (primString; primStringModel st) c) nA s)
| dn_normal_prim_array Γ a c nA s nTy nDef nVals :
    primitive_constant Σ primArray = Some c ->
    normal_derivation (nj_type_whnf Γ (prim_type (primArray; primArrayModel a) c) nA s) ->
    normal_derivation (nj_type Γ a.(array_type) nTy (sType a.(array_universe))) ->
    normal_derivation (nj_normal Γ a.(array_default) nDef a.(array_type) nTy (sType a.(array_universe))) ->
    normal_derivation (nj_prims Γ a.(array_type) nTy (sType a.(array_universe)) a.(array_value) nVals) ->
    normal_derivation (nj_normal_whnf Γ (tPrim (primArray; primArrayModel a))
      (nfPrimArray (nfUniverse a.(array_universe)) nTy nDef nVals)
      (prim_type (primArray; primArrayModel a) c) nA s)
| dn_normal_record Γ t ind mdecl idecl cdecl u params
    nI s nargs :
    declared_constructor Σ (ind, 0) mdecl idecl cdecl ->
    normal_derivation (nj_whnf Γ t) ->
    eta_record idecl = true ->
    normal_derivation (nj_type_whnf Γ (tInd ind u params) nI s) ->
    normal_derivation (nj_args Γ
      (params ++ record_projections ind mdecl idecl u params t)
      (List.rev (cstr_telescope ind mdecl cdecl u)) nargs) ->
    normal_derivation (nj_normal_whnf Γ t
      (nfConstruct ind 0 (normal_instance u) nargs)
      (tInd ind u params) nI s)
| dn_normal_cofix Γ mfix idx decl args i u params mdecl idecl
    nds nargs T nI s nT sT :
    nth_error mfix idx = Some decl ->
    declared_inductive Σ i mdecl idecl -> eta_record idecl = false ->

    cofix_guard Σ Γ mfix ->
    wf_cofixpoint Σ mfix ->
    normal_derivation (nj_type_whnf Γ (tInd i u params) nI s) ->
    normal_derivation (nj_mfix Γ (fix_context mfix) mfix nds) ->
    normal_derivation (nj_spine Γ (tCoFix mfix idx) decl.(dtype) args nargs T) ->
    normal_derivation (nj_type Γ T nT sT) ->
    (* The declared type may carry lifts the stored one lacks: the forms
       agree up to lifts, so only the relevance of the sorts agrees. *)
    normal_type_el_eqb Σ s nI sT nT = true ->
    relevance_of_sort s = relevance_of_sort sT ->
    normal_derivation (nj_normal_whnf Γ (mkApps (tCoFix mfix idx) args)
      (nfCoFix idx nds nargs) (tInd i u params) nI s)
| dn_normal_neutral Γ t A n nA s A' nA' s' :
    (* The stored type and the inferred one have equal normal forms up to
       lifts, so the relevance of their sorts agrees. *)
    relevance_of_sort s = relevance_of_sort s' ->
    normal_derivation (nj_type_whnf Γ A nA s) ->
    (match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end) ->
    (forall i u args mdecl idecl, A = tInd i u args ->
      declared_inductive Σ i mdecl idecl -> eta_record idecl = false) ->
    normal_derivation (nj_neutral Γ t n A' s') ->
    normal_derivation (nj_type Γ A' nA' s') ->
    normal_type_el_eqb Σ s nA s' nA' = true ->
    normal_derivation (nj_normal_whnf Γ t n A nA s)
| dn_neutral_rel Γ i decl s nA :
    nth_error Γ i = Some decl ->
    (* The declaration records the sort of its type, and lifting keeps it. *)
    normal_sort_eqb Σ s decl.(decl_sort) = true ->
    normal_derivation (nj_whne Γ (tRel i)) ->
    normal_derivation (nj_type Γ (lift0 (S i) decl.(decl_type)) nA s) ->
    normal_derivation (nj_neutral Γ (tRel i) (nfRel i)
      (lift0 (S i) decl.(decl_type)) s)
| dn_neutral_const Γ c u decl s nA :
    declared_constant Σ c decl ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    normal_derivation (nj_whne Γ (tConst c u)) ->
    normal_derivation (nj_type Γ decl.(cst_type)@[u] nA s) ->
    normal_derivation (nj_neutral Γ (tConst c u)
      (nfConst c (normal_instance u)) decl.(cst_type)@[u] s)
| dn_neutral_app Γ na sA sB A B f a S nf nA nB narg na' sA' sB' A' B' nTf narg' nA' :
    normal_derivation (nj_whne Γ (tApp na sA sB A B f a)) ->
    isFixApp f = false -> isSortRel sA na.(binder_relevance) ->
    (* The head is applied, so the type its own judgement stands at is a
       PRODUCT, and that type's sort is the product sort the annotation's two
       sorts build.  Neither is forced to be the node's own product, which is
       what the comparison of the two normal forms below says instead; a head
       whose type is let-headed is brought to this shape by [dn_neutral_red].
       The result type is read off that product, as an algorithm inferring the
       head's type computes it, and the argument is also normalized at the
       product's domain.  The recorded normal form keeps the annotations. *)
    wf_sort Σ S ->
    normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
    normal_derivation (nj_neutral Γ f nf (tProd na' sA' sB' A' B') S) ->
    normal_derivation (nj_type Γ (tProd na' sA' sB' A' B') nTf S) ->
    normal_derivation (nj_type Γ A nA sA) ->
    normal_derivation (nj_type (Γ ,, vass na sA A) B nB sB) ->
    normal_form_eqb Σ nTf (nfProd na.(binder_relevance) sA sB nA nB) = true ->
    normal_derivation (nj_normal Γ a narg A nA sA) ->
    normal_derivation (nj_normal Γ a narg' A' nA' sA') ->
    normal_derivation (nj_neutral Γ (tApp na sA sB A B f a)
      (nfApp na.(binder_relevance) sA sB nf nA nB narg)
      (B'{0 := a}) sB')
| dn_neutral_proj Γ p u params s c mdecl idecl cdecl pdecl
    sr nI nparams nc nfield u' args src nTc nfield' :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    #|params| = mdecl.(ind_npars) ->
    normal_derivation (nj_whne Γ (tProj p u params s c)) ->
    normal_derivation (nj_type Γ (tInd p.(proj_ind) u params) nI sr) ->
    normal_derivation (nj_args Γ params
      (List.rev (subst_instance u (ind_params mdecl : context))) nparams) ->
    normal_sort_eqb Σ src sr = true ->
    (* The scrutinee's own judgement stands at an applied inductive, whose
       instance and parameters the comparison of the two normal forms below
       relates to the stored ones. *)
    normal_derivation (nj_neutral Γ c nc (tInd p.(proj_ind) u' args) src) ->
    normal_derivation (nj_type Γ (tInd p.(proj_ind) u' args) nTc src) ->
    normal_form_eqb Σ nI nTc = true ->
    normal_derivation (nj_type Γ
      (subst0 (c :: List.rev params) pdecl.(proj_type)@[u]) nfield s) ->
    eq_sort Σ  (subst_instance_sort u pdecl.(proj_sort)) s ->
    (* The result type is read off the scrutinee's type, as an algorithm that
       infers it computes it, and is normalized there as well. The stored
       instance and parameters still determine the recorded normal form. *)
    #|args| = mdecl.(ind_npars) ->
    normal_derivation (nj_type Γ
      (subst0 (c :: List.rev args) pdecl.(proj_type)@[u']) nfield' s) ->
    normal_derivation (nj_neutral Γ (tProj p u params s c)
      (nfProj p (normal_instance u) nparams s nc)
      (subst0 (c :: List.rev args) pdecl.(proj_type)@[u']) s)
| dn_neutral_case Γ ci p c brs mdecl idecl ps si sI
    nparams nctx nret nbs nc nI Tc nTc :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->

    normal_case_constraints Σ ci p ps mdecl idecl ->
    normal_derivation (nj_whne Γ (tCase ci p c brs)) ->
    normal_derivation (nj_args Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope mdecl idecl p.(puinst))) nparams) ->
    normal_derivation (nj_context Γ
      (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
    normal_derivation (nj_type
      (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
      p.(preturn) nret ps) ->
    normal_derivation (nj_branches Γ ci mdecl idecl p 0
      idecl.(ind_ctors) brs nbs) ->
    normal_derivation (nj_type_whnf Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sI) ->
    (* As at a projection: the scrutinee is matched on, so the type its own
       judgement stands at is an applied INDUCTIVE at a sort comparable to the
       one the predicate's instance and parameters build. *)
    (match Tc with tInd _ _ _ => True | _ => False end) ->
    normal_sort_eqb Σ si sI = true ->
    normal_derivation (nj_neutral Γ c nc Tc si) ->
    normal_derivation (nj_type Γ Tc nTc si) ->
    normal_form_eqb Σ nI nTc = true ->
    normal_derivation (nj_neutral Γ (tCase ci p c brs)
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
        (normal_instance p.(puinst)) nparams nctx nret nbs nc nfNil)
      (case_result_type ci mdecl idecl p p.(pindices) c) ps)
| dn_neutral_case_irrel Γ ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs)
    nl nr nparams nctx nret nbs nc nI ps :
    normal_derivation (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
    normal_derivation (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
    normal_case_guard Σ (ic_cdecl d) nl nr = false ->

    normal_case_constraints Σ ci p ps d.(ic_mdecl) d.(ic_idecl) ->
    normal_derivation (nj_args Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams) ->
    normal_derivation (nj_context Γ
      (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) nctx) ->
    normal_derivation (nj_type
      (Γ ,,, case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)
      p.(preturn) nret ps) ->
    normal_derivation (nj_branches Γ ci d.(ic_mdecl) d.(ic_idecl) p 0
      [d.(ic_cdecl)] [d.(ic_branch)] nbs) ->
    normal_derivation (nj_normal Γ c nc
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp) ->
    normal_derivation (nj_neutral Γ (tCase ci p c brs)
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
        (normal_instance p.(puinst)) nparams nctx nret nbs nc
        (nfCons nl (nfCons nr nfNil)))
      (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p p.(pindices) c) ps)
| dn_neutral_case_empty Γ ci p c mdecl idecl ps
    nparams nctx nret nc nI :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_ctors) = [] -> idecl.(ind_relevance) = Irrelevant ->

    normal_case_constraints Σ ci p ps mdecl idecl ->
    normal_derivation (nj_args Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope mdecl idecl p.(puinst))) nparams) ->
    normal_derivation (nj_context Γ
      (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
    normal_derivation (nj_type
      (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
      p.(preturn) nret ps) ->
    normal_derivation (nj_normal Γ c nc
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp) ->
    normal_derivation (nj_neutral Γ (tCase ci p c [])
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
        (normal_instance p.(puinst)) nparams nctx nret nfNil nc nfNil)
      (case_result_type ci mdecl idecl p p.(pindices) c) ps)
| dn_neutral_fix Γ mfix idx decl args A nds nargs s nA :
    nth_error mfix idx = Some decl ->

    fix_guard Σ Γ mfix ->
    wf_fixpoint Σ mfix ->
    normal_derivation (nj_whne Γ (mkApps (tFix mfix idx) args)) ->
    normal_derivation (nj_mfix Γ (fix_context mfix) mfix nds) ->
    normal_derivation (nj_spine Γ (tFix mfix idx) decl.(dtype) args nargs A) ->
    normal_derivation (nj_type Γ A nA s) ->
    normal_derivation (nj_neutral Γ (mkApps (tFix mfix idx) args)
      (nfFix idx nds nargs) A s)
(* A neutral at a stuck lift of an inductive is also a neutral at the
   inductive, as [type_Lower] types it there (TO_REVIEW note 44): this is what
   lets a projection or a match take a scrutinee read at [tUp s s' (tInd ..)]. *)
| dn_neutral_lower Γ t n s s' i u args :
    normal_derivation (nj_neutral Γ t n (tUp s s' (tInd i u args)) s') ->
    normal_derivation (nj_neutral Γ t n (tInd i u args) s)
| dn_neutral_red Γ t A A' s n :
    normal_derivation (nj_neutral Γ t n A s) ->
    normal_derivation (nj_red_type Γ A A' s) ->
    normal_derivation (nj_neutral Γ t n A' s)
| dn_spine_nil Γ h T : normal_derivation (nj_spine Γ h T [] nfNil T)
| dn_spine_cons Γ h a args nA nB narg nargs T' T nT sT na' sA' sB' A' B' nA' narg' :
    (* The incoming type's sort is the product sort this step's annotation
       builds.  Unlike [dn_neutral_app] the type itself is NOT required to be a
       product, because a spine starts at a definition's declared type, which
       may be let-headed, and nothing re-indexes a spine's incoming type. *)
    (* A lifted product type has a larger sort than its annotation. *)
    relevance_of_sort sT =
      relevance_of_sort (Sort.sort_of_product a.(aa_sdom) a.(aa_scod)) ->
    normal_derivation (nj_type Γ T nT sT) ->
    isSortRel a.(aa_sdom) a.(aa_name).(binder_relevance) ->
    normal_derivation (nj_type Γ a.(aa_dom) nA a.(aa_sdom)) ->
    normal_derivation (nj_type (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
      a.(aa_cod) nB a.(aa_scod)) ->
    normal_type_el_eqb Σ sT nT (Sort.sort_of_product a.(aa_sdom) a.(aa_scod))
      (nfProd a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod) nA nB) = true ->
    normal_derivation (nj_normal Γ a.(aa_arg) narg a.(aa_dom) nA a.(aa_sdom)) ->
    (* The spine continues at the codomain of the product the incoming type
       reduces to, as an algorithm that infers the head's type computes it;
       the argument is also normalized at that product's domain. *)
    normal_derivation (nj_red_type Γ T (tProd na' sA' sB' A' B') sT) ->
    normal_derivation (nj_type Γ A' nA' sA') ->
    normal_derivation (nj_normal Γ a.(aa_arg) narg' A' nA' sA') ->
    normal_derivation (nj_spine Γ
      (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)
        h a.(aa_arg))
      (B'{0 := a.(aa_arg)}) args nargs T') ->
    normal_derivation (nj_spine Γ h T
      (a :: args)
      (nfCons (nfArg a.(aa_name).(binder_relevance)
        a.(aa_sdom) a.(aa_scod) nA nB narg) nargs) T')

(* Each step normalizes its incoming type, including a let at its head.
   The result type is determined by the annotations on the final application. *)

(* Saturated inductive and constructor nodes carry plain arguments, so their
   normal forms follow the declared telescope, including let entries. *)
| dn_args_nil Γ : normal_derivation (nj_args Γ [] [] nfNil)
| dn_args_ass Γ na s A a args Δ nA na' nargs :
    isSortRel s na.(binder_relevance) ->
    normal_derivation (nj_type Γ A nA s) ->
    normal_derivation (nj_normal Γ a na' A nA s) ->
    normal_derivation (nj_args Γ args (subst_telescope [a] 0 Δ) nargs) ->
    normal_derivation (nj_args Γ (a :: args) (vass na s A :: Δ)
      (nfCons na' nargs))
(* Definitions supply substitutions, but contribute no argument form. *)
| dn_args_def Γ na s b A args Δ nargs :
    isSortRel s na.(binder_relevance) ->
    normal_derivation (nj_args Γ args (subst_telescope [b] 0 Δ) nargs) ->
    normal_derivation (nj_args Γ args (vdef na s b A :: Δ) nargs)
| dn_prims_nil Γ A nA s : normal_derivation (nj_prims Γ A nA s [] nfNil)
| dn_prims_cons Γ A nA s v vs nv nvs :
    normal_derivation (nj_normal Γ v nv A nA s) ->
    normal_derivation (nj_prims Γ A nA s vs nvs) ->
    normal_derivation (nj_prims Γ A nA s (v :: vs) (nfCons nv nvs))
| dn_context_nil Γ : normal_derivation (nj_context Γ [] nfNil)
| dn_context_assum Γ Δ na s A nΔ nA :
    isSortRel s na.(binder_relevance) ->
    normal_derivation (nj_context Γ Δ nΔ) ->
    normal_derivation (nj_type (Γ ,,, Δ) A nA s) ->
    normal_derivation (nj_context Γ (vass na s A :: Δ)
      (nfCons (nfAssum na.(binder_relevance) s nA) nΔ))
| dn_context_def Γ Δ na s b A nΔ nA nb :
    isSortRel s na.(binder_relevance) ->
    normal_derivation (nj_context Γ Δ nΔ) ->
    normal_derivation (nj_type (Γ ,,, Δ) A nA s) ->
    normal_derivation (nj_normal (Γ ,,, Δ) b nb A nA s) ->
    normal_derivation (nj_context Γ (vdef na s b A :: Δ)
      (nfCons (nfDef na.(binder_relevance) s nA nb) nΔ))
| dn_branches_nil Γ ci mdecl idecl p k :
    normal_derivation (nj_branches Γ ci mdecl idecl p k [] [] nfNil)
| dn_branches_cons Γ ci mdecl idecl p k cdecl ctors br brs
    s nctx nty nb nbs :
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
    normal_sort_eqb Σ s p.(psort) = true ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
      (case_predicate_term ci mdecl idecl p) k cdecl in
    normal_derivation (nj_context Γ cbty.1 nctx) ->
    normal_derivation (nj_type (Γ ,,, cbty.1) cbty.2 nty s) ->
    normal_derivation (nj_normal (Γ ,,, cbty.1) br.(bbody) nb cbty.2 nty s) ->
    normal_derivation (nj_branches Γ ci mdecl idecl p (S k) ctors brs nbs) ->
    normal_derivation (nj_branches Γ ci mdecl idecl p k
      (cdecl :: ctors) (br :: brs)
      (nfCons (nfBranch nctx nty nb) nbs))
| dn_mfix_nil Γ Ξ : normal_derivation (nj_mfix Γ Ξ [] nfNil)
| dn_mfix_cons Γ Ξ d ds nty nty_lift nb nds :
    isSortRel d.(dsort) d.(dname).(binder_relevance) ->
    normal_derivation (nj_type Γ d.(dtype) nty d.(dsort)) ->
    normal_derivation (nj_normal (Γ ,,, Ξ) d.(dbody) nb
      (lift0 #|Ξ| d.(dtype)) nty_lift d.(dsort)) ->
    normal_derivation (nj_mfix Γ Ξ ds nds) ->
    normal_derivation (nj_mfix Γ Ξ (d :: ds)
      (nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg)
        d.(dsort) nty nb) nds))
(** Explicit universe lifts (see the design sketch in [pcuic/PCUICLiftDesign.txt]). A lift between equal
    sorts is dropped, two lifts merge, and a lift on a product moves into the
    codomain; otherwise the lift is stuck and its normal form is [nfUp]. A
    lift is never weak-head neutral: it is a type, and its own whnf rules
    below keep [dn_type_neutral] from applying to it. *)
| dn_up_refl Γ s s' A :
    normal_sort_eqb Σ s s' = true ->
    normal_derivation (nj_step Γ (tUp s s' A) A)
| dn_up_up Γ s s' s'' A :
    normal_sort_eqb Σ s' s'' = false ->
    normal_derivation (nj_step Γ (tUp s' s'' (tUp s s' A)) (tUp s s'' A))
| dn_up_prod Γ s s' na sA sB A B :
    normal_sort_eqb Σ s s' = false ->
    normal_sort_eqb Σ s (Sort.sort_of_product sA sB) = true ->
    normal_derivation (nj_step Γ (tUp s s' (tProd na sA sB A B))
      (tProd na sA s' A (tUp sB s' B)))
| dn_step_up Γ s s' A A' :
    normal_sort_eqb Σ s s' = false ->
    (match A with tUp _ _ _ => False | _ => True end) ->
    normal_derivation (nj_step Γ A A') ->
    normal_derivation (nj_step Γ (tUp s s' A) (tUp s s' A'))
| dn_whnf_up_ne Γ s s' A :
    normal_sort_eqb Σ s s' = false ->
    normal_derivation (nj_whne Γ A) ->
    normal_derivation (nj_whnf Γ (tUp s s' A))
| dn_whnf_up_ind Γ s s' i u args :
    normal_sort_eqb Σ s s' = false ->
    normal_derivation (nj_whnf Γ (tUp s s' (tInd i u args)))
| dn_whnf_up_sort Γ s s' k :
    normal_sort_eqb Σ s s' = false ->
    normal_derivation (nj_whnf Γ (tUp s s' (tSort k)))
| dn_type_up Γ s s' A nA S :
    wf_sort Σ S -> wf_sort Σ s' -> normal_sort_eqb Σ S s' = true ->
    normal_sort_eqb Σ s s' = false ->
    leq_sort (global_ext_constraints Σ) s s' ->
    normal_derivation (nj_type_whnf Γ A nA s) ->
    normal_derivation (nj_type_whnf Γ (tUp s s' A) (nf_up s s' nA) S)
(* A stuck lift read as a term of a sort, as [dn_normal_ind]. *)
| dn_normal_up Γ s s' A nA S U :
    wf_sort Σ S ->
    normal_derivation (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
    normal_sort_eqb Σ S s' = true ->
    normal_sort_eqb Σ s s' = false ->
    leq_sort (global_ext_constraints Σ) s s' ->
    (* The lift is stuck, as for [dn_normal_at_up]. *)
    normal_derivation (nj_whnf Γ (tUp s s' A)) ->
    normal_derivation (nj_type_whnf Γ A nA s) ->
    normal_derivation (nj_normal_whnf Γ (tUp s s' A) (nf_up s s' nA)
      (tSort S) (nfSort S) U)
(* A term at a stuck lift is normalized at the lifted type. *)
| dn_normal_at_up Γ t n s s' A nA S :
    wf_sort Σ S -> wf_sort Σ s' -> normal_sort_eqb Σ S s' = true ->
    normal_sort_eqb Σ s s' = false ->
    leq_sort (global_ext_constraints Σ) s s' ->
    (* The lifted type is stuck (a whnf), so no redex hides under it. *)
    normal_derivation (nj_whnf Γ (tUp s s' A)) ->
    normal_derivation (nj_normal_whnf Γ t n A nA s) ->
    normal_derivation (nj_normal_whnf Γ t n (tUp s s' A) (nf_up s s' nA) S)
(** The arity lift (TO_REVIEW notes 87 to 89, and 94 for the lazy push).
    The lift and the application are ordinary evaluation frames: the lifted
    function reduces in place, under the lift ([dn_step_upA]) and under the
    application ([dn_step_app]).  The lift is a value once the lifted function
    is a weak head normal form (so its erasure, the erasure of the function,
    is stuck when it is a value), and only then does an applied lift step, to
    the lift of the application at the instantiated arity ([dn_upA_beta]).
    Deep normal forms eta expand it by [dn_normal_fun] at its product type. *)
| dn_upA_beta Γ na sA sB A B na' sA' sB' A' B' s s' f a :
    arity_concl B' = Some s ->
    normal_derivation (nj_whnf Γ f) ->
    normal_derivation (nj_step Γ
      (tApp na sA sB A B (tUpA (tProd na' sA' sB' A' B') s' f) a)
      (up_at (B'{0 := a}) s' (tApp na' sA' sB' A' B' f a)))
| dn_step_upA Γ T s' f f' :
    normal_derivation (nj_step Γ f f') ->
    normal_derivation (nj_step Γ (tUpA T s' f) (tUpA T s' f'))
| dn_whnf_upA Γ T s' f :
    normal_derivation (nj_whnf Γ f) ->
    normal_derivation (nj_whnf Γ (tUpA T s' f))
| dn_nat_literal Γ ind value :
    normal_derivation (nj_step Γ (tNat ind value) (nat_literal_view ind value))
(** A string literal steps to its expansion (lazy, as Lean's kernel). *)
| dn_str_literal Γ n p e :
    normal_derivation (nj_step Γ (tStr n p e) e).

Derive Signature for normal_derivation.
End Derivations.

Definition whred1 {cf : checker_flags} {gc : GuardChecker} Σ Γ t u :=
  @normal_derivation cf gc Σ (nj_step Γ t u).
Definition whred {cf : checker_flags} {gc : GuardChecker} Σ Γ t u :=
  @normal_derivation cf gc Σ (nj_red Γ t u).
Definition whne {cf : checker_flags} {gc : GuardChecker} Σ Γ t :=
  @normal_derivation cf gc Σ (nj_whne Γ t).
Definition whnf {cf : checker_flags} {gc : GuardChecker} Σ Γ t :=
  @normal_derivation cf gc Σ (nj_whnf Γ t).
Definition deep_type {cf : checker_flags} {gc : GuardChecker} Σ Γ A nA s :=
  @normal_derivation cf gc Σ (nj_type Γ A nA s).
Definition deep_type_whnf {cf : checker_flags} {gc : GuardChecker} Σ Γ A nA s :=
  @normal_derivation cf gc Σ (nj_type_whnf Γ A nA s).
Definition deep_normal {cf : checker_flags} {gc : GuardChecker} Σ Γ t n A nA s :=
  @normal_derivation cf gc Σ (nj_normal Γ t n A nA s).
Definition deep_normal_whnf {cf : checker_flags} {gc : GuardChecker} Σ Γ t n A nA s :=
  @normal_derivation cf gc Σ (nj_normal_whnf Γ t n A nA s).
Definition deep_neutral {cf : checker_flags} {gc : GuardChecker} Σ Γ t n A s :=
  @normal_derivation cf gc Σ (nj_neutral Γ t n A s).
Definition deep_spine {cf : checker_flags} {gc : GuardChecker} Σ Γ h T args n T' :=
  @normal_derivation cf gc Σ (nj_spine Γ h T args n T').
Definition deep_args {cf : checker_flags} {gc : GuardChecker} Σ Γ args Δ n :=
  @normal_derivation cf gc Σ (nj_args Γ args Δ n).
Definition deep_prims {cf : checker_flags} {gc : GuardChecker} Σ Γ A nA s values n :=
  @normal_derivation cf gc Σ (nj_prims Γ A nA s values n).
Definition deep_red_type {cf : checker_flags} {gc : GuardChecker} Σ Γ A A' s :=
  @normal_derivation cf gc Σ (nj_red_type Γ A A' s).
Definition deep_red_term {cf : checker_flags} {gc : GuardChecker} Σ Γ t t' A s :=
  @normal_derivation cf gc Σ (nj_red_term Γ t t' A s).
Definition deep_context {cf : checker_flags} {gc : GuardChecker} Σ Γ Δ n :=
  @normal_derivation cf gc Σ (nj_context Γ Δ n).
Definition deep_branches {cf : checker_flags} {gc : GuardChecker} Σ Γ ci mdecl idecl p k ctors brs n :=
  @normal_derivation cf gc Σ (nj_branches Γ ci mdecl idecl p k ctors brs n).
Definition deep_mfix {cf : checker_flags} {gc : GuardChecker} Σ Γ Ξ defs n :=
  @normal_derivation cf gc Σ (nj_mfix Γ Ξ defs n).

(** The same pair of deep type forms decides whether an irrelevant singleton
    case takes its iota step or remains weak-head neutral.  The scrutinee is
    not normalized to make this decision. *)
Definition irrelevant_case_guard_decision {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) nl nr
    (hl : deep_type Σ (ic_context d) (ic_left d) nl p.(psort))
    (hr : deep_type Σ (ic_context d) (ic_right d) nr p.(psort)) nparams
    (hp : deep_args Σ Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams) :
  whred1 Σ Γ (tCase ci p c brs) (ic_reduct d) +
  whne Σ Γ (tCase ci p c brs).
Proof.
  destruct (normal_case_guard Σ (ic_cdecl d) nl nr) eqn:h.
  - left. eapply dn_iota_irrel; eassumption.
  - right. eapply dn_whne_case_irrel; eassumption.
Defined.

Definition normalization_boundary {cf : checker_flags} {gc : GuardChecker} Σ j : Type :=
  match j with
  | nj_normal Γ _ _ A nA s => deep_type Σ Γ A nA s
  | nj_normal_whnf Γ _ _ A nA s => deep_type_whnf Σ Γ A nA s
  | _ => unit
  end.

Lemma normal_derivation_boundary {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : normal_derivation Σ j) : normalization_boundary Σ j.
Proof.
  induction h; cbn [normalization_boundary] in *; try exact tt;
    unfold deep_type, deep_type_whnf in *;
    eauto using dn_type_red, dn_type_sort, dn_type_prod, dn_type_ind, dn_type_up.
Qed.

Lemma deep_normal_boundary {cf : checker_flags} {gc : GuardChecker} Σ Γ t n A nA s :
  deep_normal Σ Γ t n A nA s -> deep_type Σ Γ A nA s.
Proof. exact (normal_derivation_boundary Σ (nj_normal Γ t n A nA s)). Qed.

Lemma deep_normal_whnf_boundary {cf : checker_flags} {gc : GuardChecker} Σ Γ t n A nA s :
  deep_normal_whnf Σ Γ t n A nA s -> deep_type_whnf Σ Γ A nA s.
Proof. exact (normal_derivation_boundary Σ (nj_normal_whnf Γ t n A nA s)). Qed.
