(* Distributed under the terms of the MIT license. *)
(** Certified deep normalization for the fully annotated syntax. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICCases PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Export PCUICNormalForms.

(** The [TypingCertificates] namespace contains normalization judgments
    with typing evidence for their source terms, types, and components. *)
Module TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The motive and branch type are computed from the annotations of the
    predicate and from the declared inductive telescope. *)
Definition case_predicate_term ci mdecl idecl (p : predicate term) :=
  case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p.

Definition case_result_type ci mdecl idecl p indices c :=
  case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p indices c.

Definition case_branch_result ci mdecl idecl p br cdecl :=
  case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_predicate_term ci mdecl idecl p) 0 cdecl.

Definition case_comparison_left ci mdecl idecl p br cdecl indices c :=
  lift0 #|(case_branch_result ci mdecl idecl p br cdecl).1|
    (case_result_type ci mdecl idecl p indices c).

(** All declaration and typing information required by an irrelevant
    singleton elimination is fixed before testing the two deep type forms. *)
Record irrelevant_case_data {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (ci : case_info) (p : predicate term) (c : term)
    (brs : list (branch term)) : Type := {
  ic_mdecl : mutual_inductive_body;
  ic_idecl : one_inductive_body;
  ic_cdecl : constructor_body;
  ic_branch : branch term;
  ic_sort : sort;
  ic_declared : declared_inductive Σ ci.(ci_ind) ic_mdecl ic_idecl;
  ic_relevance : ic_idecl.(ind_relevance) = Irrelevant;
  ic_elimination : forall s, is_allowed_ind_elimination ic_idecl.(ind_kelim) s;
  ic_scrutinee : typing Σ Γ c
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)));
  ic_irrelevant : is_irrelevant typing Σ Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)));
  ic_one_constructor : ic_idecl.(ind_ctors) = [ic_cdecl];
  ic_one_branch : brs = [ic_branch];
  ic_case_typing : typing Σ Γ (tCase ci p c brs)
    (case_result_type ci ic_mdecl ic_idecl p p.(pindices) c);
  ic_context_wf : wf_local Σ
    (Γ ,,, (case_branch_result ci ic_mdecl ic_idecl p ic_branch ic_cdecl).1);
  ic_left_typing : typing Σ
    (Γ ,,, (case_branch_result ci ic_mdecl ic_idecl p ic_branch ic_cdecl).1)
    (case_comparison_left ci ic_mdecl ic_idecl p ic_branch ic_cdecl p.(pindices) c)
    (tSort ic_sort);
  ic_right_typing : typing Σ
    (Γ ,,, (case_branch_result ci ic_mdecl ic_idecl p ic_branch ic_cdecl).1)
    (case_branch_result ci ic_mdecl ic_idecl p ic_branch ic_cdecl).2
    (tSort ic_sort)
}.

Arguments ic_mdecl {cf Σ Γ ci p c brs} _.
Arguments ic_idecl {cf Σ Γ ci p c brs} _.
Arguments ic_cdecl {cf Σ Γ ci p c brs} _.
Arguments ic_branch {cf Σ Γ ci p c brs} _.
Arguments ic_sort {cf Σ Γ ci p c brs} _.
Arguments ic_declared {cf Σ Γ ci p c brs} _.
Arguments ic_relevance {cf Σ Γ ci p c brs} _.
Arguments ic_elimination {cf Σ Γ ci p c brs} _.
Arguments ic_scrutinee {cf Σ Γ ci p c brs} _.
Arguments ic_irrelevant {cf Σ Γ ci p c brs} _.
Arguments ic_one_constructor {cf Σ Γ ci p c brs} _.
Arguments ic_one_branch {cf Σ Γ ci p c brs} _.
Arguments ic_case_typing {cf Σ Γ ci p c brs} _.
Arguments ic_context_wf {cf Σ Γ ci p c brs} _.
Arguments ic_left_typing {cf Σ Γ ci p c brs} _.
Arguments ic_right_typing {cf Σ Γ ci p c brs} _.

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

(** All mutually recursive normalization judgments share one index, as in
    the normalization development for the unannotated syntax.  Application
    spines contain [app_annot] entries and fixpoint definitions contain their
    stored sorts. *)
Inductive normalization_judgment : Type :=
| nj_step (Γ : context) (t u : term)
| nj_red (Γ : context) (t u : term)
| nj_red_type (Γ : context) (A A' : term) (s : sort)
| nj_red_term (Γ : context) (t t' A : term) (s : sort)
| nj_whne (Γ : context) (t : term)
| nj_whnf (Γ : context) (t : term)
| nj_type (Γ : context) (A : term) (nA : normal_form) (s : sort)
| nj_type_whnf (Γ : context) (A : term) (nA : normal_form) (s : sort)
| nj_normal (Γ : context) (t : term) (n : normal_form)
    (A : term) (nA : normal_form) (s : sort)
| nj_normal_whnf (Γ : context) (t : term) (n : normal_form)
    (A : term) (nA : normal_form) (s : sort)
| nj_neutral (Γ : context) (t : term) (n : normal_form) (A : term) (s : sort)
(* The spine carries the HEAD it applies, because each step needs the typing of
   the partial application at the product that step's annotation stores; see
   [dn_spine_cons]. *)
| nj_spine (Γ : context) (h : term) (T : term) (args : list app_annot)
    (n : normal_form) (T' : term)
| nj_args (Γ : context) (args : list term) (Δ : context) (n : normal_form)
| nj_context (Γ Δ : context) (n : normal_form)
| nj_branches (Γ : context) (ci : case_info) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) (p : predicate term) (k : nat)
    (ctors : list constructor_body) (brs : list (branch term)) (n : normal_form)
| nj_mfix (Γ Ξ : context) (defs : mfixpoint) (n : normal_form).

Derive NoConfusion for normalization_judgment.

Definition isFixApp (t : term) : bool :=
  match head t with tFix _ _ => true | _ => false end.

Section Derivations.
Context {cf : checker_flags} (Σ : global_env_ext).

(** The operational layer uses the annotations on the node.  The matches
    generated by irrelevant iota read their annotations from the declared
    constructor telescope. *)
Inductive certified_derivation : normalization_judgment -> Type :=
| dn_beta Γ na sA sB A B na' sA' sB' A' B' b a :
    certified_derivation (nj_step Γ
      (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a}))
| dn_zeta Γ na sB b B t T :
    certified_derivation (nj_step Γ (tLetIn na sB b B t T) (t{0 := b}))
| dn_rel Γ i body :
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    certified_derivation (nj_step Γ (tRel i) (lift0 (S i) body))
| dn_delta Γ c decl body u :
    declared_constant Σ c decl -> decl.(cst_body) = Some body ->
    certified_derivation (nj_step Γ (tConst c u) body@[u])
(* The scrutinee's indices are quantified rather than read off the
   predicate, exactly as [cumul_iota_rel] quantifies them.  Demanding
   [p.(pindices)] here made the operational rule ask for more than the
   declarative one, so a conversion that fires iota could not produce the
   step that the normalizer takes. *)
| dn_iota Γ ci k u args p brs br mdecl idecl indices T :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->
    typing Σ Γ (tConstruct ci.(ci_ind) k u args)
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
    nth_error brs k = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    certified_derivation (nj_step Γ
      (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
      (iota_red ci.(ci_npar) p args br))
| dn_iota_irrel Γ ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
    certified_derivation (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
    certified_derivation (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
    normal_case_guard Σ (ic_cdecl d) nl nr = true ->
    certified_derivation (nj_step Γ (tCase ci p c brs) (ic_reduct d))
| dn_cofix_proj Γ p u pars s mfix idx args narg fn T :
    typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
    typing Σ Γ (tProj p u pars s (mkApps fn args)) T ->
    unfold_cofix mfix idx = Some (narg, fn) ->
    certified_derivation (nj_step Γ
      (tProj p u pars s (mkApps (tCoFix mfix idx) args))
      (tProj p u pars s (mkApps fn args)))
(* Projection selects the same field when the constructor's parameters are
   convertible to the stored ones. The instances are compared as in the
   computational rule; typing certificates justify the source and field. *)
| dn_proj Γ p u pars s args u' arg T mdecl idecl cdecl pdecl :
    typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
    typing Σ Γ arg T ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    ctx_inst (typing Σ) Γ args
      (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) ->
    normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
    certified_derivation (nj_step Γ
      (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg)
| dn_fix Γ mfix idx args narg fn a Targ T :
    typing Σ Γ (mkApps (tFix mfix idx) args) T ->
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg (map aa_arg args) = true ->
    nth_error args narg = Some a ->
    typing Σ Γ a.(aa_arg) Targ ->
    is_relevant typing Σ Γ Targ ->
    certified_derivation (nj_step Γ
      (mkApps (tFix mfix idx) args) (mkApps fn args))
| dn_fix_arg Γ mfix idx pre a suffix a' narg fn Targ :
    unfold_fix mfix idx = Some (narg, fn) ->
    #|pre| = narg ->
    typing Σ Γ a.(aa_arg) Targ ->
    is_relevant typing Σ Γ Targ ->
    certified_derivation (nj_step Γ a.(aa_arg) a') ->
    certified_derivation (nj_step Γ
      (mkApps (tFix mfix idx) (pre ++ a :: suffix))
      (mkApps (tFix mfix idx)
        (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
          a.(aa_dom) a.(aa_cod) a' :: suffix)))
| dn_step_app Γ na sA sB A B f f' a :
    certified_derivation (nj_step Γ f f') ->
    certified_derivation (nj_step Γ (tApp na sA sB A B f a)
      (tApp na sA sB A B f' a))
| dn_step_case Γ ci p c c' brs T mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant -> typing Σ Γ c T ->
    certified_derivation (nj_step Γ c c') ->
    certified_derivation (nj_step Γ (tCase ci p c brs) (tCase ci p c' brs))
| dn_step_proj Γ p u pars s c c' :
    certified_derivation (nj_step Γ c c') ->
    certified_derivation (nj_step Γ (tProj p u pars s c) (tProj p u pars s c'))

| dn_red_refl Γ t : certified_derivation (nj_red Γ t t)
| dn_red_step Γ t u v :
    certified_derivation (nj_step Γ t u) -> certified_derivation (nj_red Γ u v) ->
    certified_derivation (nj_red Γ t v)

| dn_whne_rel Γ i :
    option_map decl_body (nth_error Γ i) = Some None ->
    certified_derivation (nj_whne Γ (tRel i))
| dn_whne_const Γ c u decl :
    declared_constant Σ c decl -> decl.(cst_body) = None ->
    certified_derivation (nj_whne Γ (tConst c u))
| dn_whne_app Γ na sA sB A B f a :
    certified_derivation (nj_whne Γ f) -> isFixApp f = false ->
    certified_derivation (nj_whne Γ (tApp na sA sB A B f a))
| dn_whne_case Γ ci p c brs T mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant -> typing Σ Γ c T ->
    certified_derivation (nj_whne Γ c) ->
    certified_derivation (nj_whne Γ (tCase ci p c brs))
| dn_whne_case_irrel Γ ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
    certified_derivation (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
    certified_derivation (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
    normal_case_guard Σ (ic_cdecl d) nl nr = false ->
    certified_derivation (nj_whne Γ (tCase ci p c brs))
| dn_whne_case_empty Γ ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant ->
    idecl.(ind_ctors) = [] -> brs = [] ->
    typing Σ Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
    certified_derivation (nj_whne Γ (tCase ci p c brs))
| dn_whne_proj Γ p u pars s c :
    certified_derivation (nj_whne Γ c) ->
    certified_derivation (nj_whne Γ (tProj p u pars s c))
| dn_whne_fix_undef Γ mfix idx :
    unfold_fix mfix idx = None -> certified_derivation (nj_whne Γ (tFix mfix idx))
| dn_whne_fix_short Γ mfix idx args narg fn :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error (map aa_arg args) narg = None ->
    certified_derivation (nj_whne Γ (mkApps (tFix mfix idx) args))
| dn_whne_fix_stuck Γ mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error (map aa_arg args) narg = Some a ->
    certified_derivation (nj_whne Γ a) ->
    certified_derivation (nj_whne Γ (mkApps (tFix mfix idx) args))
| dn_whne_fix_irrel Γ mfix idx args narg fn a Targ :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a ->
    typing Σ Γ a.(aa_arg) Targ ->
    is_irrelevant typing Σ Γ Targ ->
    certified_derivation (nj_whne Γ (mkApps (tFix mfix idx) args))

| dn_whnf_ne Γ t : certified_derivation (nj_whne Γ t) -> certified_derivation (nj_whnf Γ t)
| dn_whnf_sort Γ s : certified_derivation (nj_whnf Γ (tSort s))
| dn_whnf_prod Γ na sA sB A B : certified_derivation (nj_whnf Γ (tProd na sA sB A B))
| dn_whnf_lambda Γ na sA sB A B t :
    certified_derivation (nj_whnf Γ (tLambda na sA sB A B t))
| dn_whnf_ind Γ i u args : certified_derivation (nj_whnf Γ (tInd i u args))
| dn_whnf_construct Γ i k u args :
    certified_derivation (nj_whnf Γ (tConstruct i k u args))
| dn_whnf_cofix Γ mfix idx : certified_derivation (nj_whnf Γ (tCoFix mfix idx))
| dn_whnf_cofix_app Γ mfix idx args :
    certified_derivation (nj_whnf Γ (mkApps (tCoFix mfix idx) args))

| dn_red_type Γ A A' s :
    typing Σ Γ A (tSort s) -> certified_derivation (nj_red Γ A A') ->
    certified_derivation (nj_whnf Γ A') ->
    cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
    certified_derivation (nj_red_type Γ A A' s)
| dn_red_term Γ t t' A s :
    typing Σ Γ A (tSort s) -> typing Σ Γ t A ->
    certified_derivation (nj_red Γ t t') -> certified_derivation (nj_whnf Γ t') ->
    cumulSpec0 typing Σ Γ Conv t t' A ->
    certified_derivation (nj_red_term Γ t t' A s)

(** Deep type normalization first exposes a weak-head representative and then
    recursively normalizes the components prescribed by its shape. *)
| dn_type_red Γ A A' nA s :
    certified_derivation (nj_red_type Γ A A' s) ->
    certified_derivation (nj_type_whnf Γ A' nA s) ->
    certified_derivation (nj_type Γ A nA s)
| dn_type_sort Γ s S :
    typing Σ Γ (tSort s) (tSort S) ->
    normal_sort_eqb Σ S (Sort.super s) = true ->
    certified_derivation (nj_type_whnf Γ (tSort s) (nfSort s) S)
| dn_type_prod Γ na sA sB A B S nA nB :
    typing Σ Γ (tProd na sA sB A B) (tSort S) ->
    normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
    certified_derivation (nj_type Γ A nA sA) ->
    certified_derivation (nj_type (Γ ,, vass na sA A) B nB sB) ->
    certified_derivation (nj_type_whnf Γ (tProd na sA sB A B)
      (nfProd na.(binder_relevance) sA sB nA nB) S)
| dn_type_ind Γ i u args mdecl idecl S nargs :
    declared_inductive Σ i mdecl idecl ->
    typing Σ Γ (tInd i u args) (tSort S) ->
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ->
    certified_derivation (nj_args Γ args
      (List.rev (ind_telescope mdecl idecl u)) nargs) ->
    certified_derivation (nj_type_whnf Γ (tInd i u args)
      (nfInd i (normal_instance u) nargs) S)
| dn_type_neutral Γ A nA s s' S :
    typing Σ Γ A (tSort s) -> certified_derivation (nj_whne Γ A) ->
    certified_derivation (nj_neutral Γ A nA (tSort s') S) ->
    normal_sort_eqb Σ s s' = true ->
    (* The neutral stands at [tSort s'], whose own sort is its successor. *)
    normal_sort_eqb Σ S (Sort.super s') = true ->
    certified_derivation (nj_type_whnf Γ A nA s)

| dn_normal_red Γ t t' A A' n nA s :
    certified_derivation (nj_red_type Γ A A' s) ->
    certified_derivation (nj_red_term Γ t t' A' s) ->
    certified_derivation (nj_normal_whnf Γ t' n A' nA s) ->
    Sort.is_sprop s = false ->
    certified_derivation (nj_normal Γ t n A nA s)
| dn_normal_proof Γ t A nA :
    typing Σ Γ t A -> certified_derivation (nj_type Γ A nA sSProp) ->
    certified_derivation (nj_normal Γ t (nfProof nA) A nA sSProp)
| dn_normal_sort Γ s S U :
    typing Σ Γ (tSort s) (tSort S) ->
    certified_derivation (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
    normal_sort_eqb Σ S (Sort.super s) = true ->
    certified_derivation (nj_normal_whnf Γ (tSort s) (nfSort s)
      (tSort S) (nfSort S) U)
| dn_normal_prod Γ na sA sB A B S U nA nB :
    typing Σ Γ (tProd na sA sB A B) (tSort S) ->
    certified_derivation (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
    normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
    certified_derivation (nj_type Γ A nA sA) ->
    certified_derivation (nj_type (Γ ,, vass na sA A) B nB sB) ->
    certified_derivation (nj_normal_whnf Γ (tProd na sA sB A B)
      (nfProd na.(binder_relevance) sA sB nA nB)
      (tSort S) (nfSort S) U)
| dn_normal_fun Γ na sA sB f A B S nA nB nf :
    typing Σ Γ f (tProd na sA sB A B) ->
    typing Σ Γ (tProd na sA sB A B) (tSort S) ->
    normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
    certified_derivation (nj_type Γ A nA sA) ->
    certified_derivation (nj_type (Γ ,, vass na sA A) B nB sB) ->
    certified_derivation (nj_normal (Γ ,, vass na sA A)
      (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
      nf B nB sB) ->
    certified_derivation (nj_normal_whnf Γ f
      (nfLambda na.(binder_relevance) sA sB nA nB nf)
      (tProd na sA sB A B)
      (nfProd na.(binder_relevance) sA sB nA nB) S)
| dn_normal_ind Γ i u args mdecl idecl S U nargs :
    declared_inductive Σ i mdecl idecl ->
    typing Σ Γ (tInd i u args) (tSort S) ->
    certified_derivation (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ->
    certified_derivation (nj_args Γ args
      (List.rev (ind_telescope mdecl idecl u)) nargs) ->
    certified_derivation (nj_normal_whnf Γ (tInd i u args)
      (nfInd i (normal_instance u) nargs) (tSort S) (nfSort S) U)
| dn_normal_construct Γ i k u args mdecl idecl cdecl v params
    nI s nargs nT sT :
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    eta_record idecl = false ->
    typing Σ Γ (tConstruct i k u args) (tInd i v params) ->
    certified_derivation (nj_type_whnf Γ (tInd i v params) nI s) ->
    certified_derivation (nj_args Γ args
      (List.rev (cstr_telescope i mdecl cdecl u)) nargs) ->
    certified_derivation (nj_type Γ (cstr_node_type i mdecl cdecl u args) nT sT) ->
    normal_form_eqb Σ nI nT = true ->
    (* Equal forms, so comparable sorts. *)
    normal_sort_eqb Σ s sT = true ->
    certified_derivation (nj_normal_whnf Γ (tConstruct i k u args)
      (nfConstruct i k (normal_instance u) nargs) (tInd i v params) nI s)
(* Eta for a record, and the criterion is that the inductive IS a record,
   not that it declares a projection: a record with no fields declares none,
   and its expansion is the constructor applied to the parameters alone. *)
| dn_normal_record Γ t ind mdecl idecl cdecl u params
    nI s nargs :
    declared_constructor Σ (ind, 0) mdecl idecl cdecl ->
    eta_record idecl = true ->
    typing Σ Γ t (tInd ind u params) ->
    certified_derivation (nj_type_whnf Γ (tInd ind u params) nI s) ->
    certified_derivation (nj_args Γ
      (params ++ record_projections ind mdecl idecl u params t)
      (List.rev (cstr_telescope ind mdecl cdecl u)) nargs) ->
    certified_derivation (nj_normal_whnf Γ t
      (nfConstruct ind 0 (normal_instance u) nargs)
      (tInd ind u params) nI s)
| dn_normal_cofix Γ mfix idx decl args i u params mdecl idecl
    nds nargs T nI s nT sT :
    nth_error mfix idx = Some decl ->
    declared_inductive Σ i mdecl idecl -> eta_record idecl = false ->
    typing Σ Γ (mkApps (tCoFix mfix idx) args) (tInd i u params) ->
    (* The premises [type_CoFix] carries about the block itself, which
       [cumul_CoFix] asks for on each side.  As at the fix rule, the typing
       above is of the APPLICATION, so no inversion of it recovers them, and
       the guard condition and the fixpoint check are transportable along
       nothing. *)
    cofix_guard Σ Γ mfix ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    wf_cofixpoint Σ mfix ->
    certified_derivation (nj_type_whnf Γ (tInd i u params) nI s) ->
    certified_derivation (nj_mfix Γ (fix_context mfix) mfix nds) ->
    certified_derivation (nj_spine Γ (tCoFix mfix idx) decl.(dtype) args nargs T) ->
    certified_derivation (nj_type Γ T nT sT) ->
    normal_form_eqb Σ nI nT = true ->
    (* As at a constructor node: equal forms, so comparable sorts. *)
    normal_sort_eqb Σ s sT = true ->
    certified_derivation (nj_normal_whnf Γ (mkApps (tCoFix mfix idx) args)
      (nfCoFix idx nds nargs) (tInd i u params) nI s)
| dn_normal_neutral Γ t A n nA s A' nA' s' :
    typing Σ Γ t A -> certified_derivation (nj_type_whnf Γ A nA s) ->
    (match A with tProd _ _ _ _ _ => False | _ => True end) ->
    (forall i u args mdecl idecl, A = tInd i u args ->
      declared_inductive Σ i mdecl idecl -> eta_record idecl = false) ->
    certified_derivation (nj_neutral Γ t n A' s') ->
    certified_derivation (nj_type Γ A' nA' s') ->
    normal_form_eqb Σ nA nA' = true ->
    (* Equal forms, so comparable sorts. *)
    normal_sort_eqb Σ s s' = true ->
    certified_derivation (nj_normal_whnf Γ t n A nA s)

| dn_neutral_rel Γ i decl s :
    nth_error Γ i = Some decl ->
    certified_derivation (nj_whne Γ (tRel i)) ->
    typing Σ Γ (lift0 (S i) decl.(decl_type)) (tSort s) ->
    (* The declaration records the sort of its type, and lifting keeps it. *)
    normal_sort_eqb Σ s decl.(decl_sort) = true ->
    certified_derivation (nj_neutral Γ (tRel i) (nfRel i)
      (lift0 (S i) decl.(decl_type)) s)
| dn_neutral_const Γ c u decl s :
    declared_constant Σ c decl ->
    typing Σ Γ (tConst c u) decl.(cst_type)@[u] ->
    certified_derivation (nj_whne Γ (tConst c u)) ->
    typing Σ Γ decl.(cst_type)@[u] (tSort s) ->
    certified_derivation (nj_neutral Γ (tConst c u)
      (nfConst c (normal_instance u)) decl.(cst_type)@[u] s)
(* The head's inferred type is reduced to a product [tProd na' sA' sB' A' B'],
   convertible to the stored product. The result type is read off that
   product, as an algorithm that infers the head's type computes it, and the
   argument is normalized at its domain as well. The stored annotations still
   determine the recorded normal form. *)
| dn_neutral_app Γ na sA sB A B f a S nf nA nB narg na' sA' sB' A' B' nTf narg' nA' :
    certified_derivation (nj_whne Γ (tApp na sA sB A B f a)) ->
    isFixApp f = false ->
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    cumulSpec0 typing Σ Γ Conv (tProd na' sA' sB' A' B') (tProd na sA sB A B)
      (tSort (Sort.sort_of_product sA sB)) ->
    certified_derivation (nj_neutral Γ f nf (tProd na' sA' sB' A' B') S) ->
    certified_derivation (nj_type Γ A nA sA) ->
    certified_derivation (nj_type (Γ ,, vass na sA A) B nB sB) ->
    certified_derivation (nj_normal Γ a narg A nA sA) ->
    normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
    certified_derivation (nj_type Γ (tProd na' sA' sB' A' B') nTf S) ->
    certified_derivation (nj_normal Γ a narg' A' nA' sA') ->
    typing Σ Γ (tApp na sA sB A B f a) (B'{0 := a}) ->
    typing Σ Γ (B'{0 := a}) (tSort sB') ->
    certified_derivation (nj_neutral Γ (tApp na sA sB A B f a)
      (nfApp na.(binder_relevance) sA sB nf nA nB narg)
      (B'{0 := a}) sB')
| dn_neutral_proj Γ p u params s c mdecl idecl cdecl pdecl
    sr nI nparams nc nfield u' args src nTc nfield' :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    (* The normal form records the instance, as [nfProj]'s [normal_instance u],
       so this rule says what that instance is: a declared one.  [type_Proj]
       asks for the same, and this is what lets the typing of a neutral
       projection be rebuilt without the typing boundary, which this file is below. *)
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    #|params| = mdecl.(ind_npars) ->
    certified_derivation (nj_whne Γ (tProj p u params s c)) ->
    certified_derivation (nj_type Γ (tInd p.(proj_ind) u params) nI sr) ->
    certified_derivation (nj_args Γ params
      (List.rev (subst_instance u (ind_params mdecl : context))) nparams) ->
    (* Connect the scrutinee's inferred type, an applied inductive, to the
       stored inductive type. *)
    cumulSpec0 typing Σ Γ Conv (tInd p.(proj_ind) u' args) (tInd p.(proj_ind) u params) (tSort sr) ->
    certified_derivation (nj_neutral Γ c nc (tInd p.(proj_ind) u' args) src) ->
    certified_derivation (nj_type Γ
      (subst0 (c :: List.rev params) pdecl.(proj_type)@[u]) nfield s) ->
    compare_sort Σ Conv (subst_instance_sort u pdecl.(proj_sort)) s ->
    normal_sort_eqb Σ src sr = true ->
    certified_derivation (nj_type Γ (tInd p.(proj_ind) u' args) nTc src) ->
    (* The result type is read off the scrutinee's inferred type, as an
       algorithm that infers it computes it. The stored instance and
       parameters still determine the recorded normal form. *)
    #|args| = mdecl.(ind_npars) ->
    certified_derivation (nj_type Γ
      (subst0 (c :: List.rev args) pdecl.(proj_type)@[u']) nfield' s) ->
    typing Σ Γ (tProj p u params s c) (subst0 (c :: List.rev args) pdecl.(proj_type)@[u']) ->
    certified_derivation (nj_neutral Γ (tProj p u params s c)
      (nfProj p (normal_instance u) nparams s nc)
      (subst0 (c :: List.rev args) pdecl.(proj_type)@[u']) s)
| dn_neutral_case Γ ci p c brs mdecl idecl ps si sI
    nparams nctx nret nbs nc nI Tc nTc :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->
    typing Σ Γ (tCase ci p c brs)
      (case_result_type ci mdecl idecl p p.(pindices) c) ->
    (* The premises [type_Case] carries beside the walks: the scrutinee at the
       inductive node, and the side conditions and branch typings, which the
       congruence [cumul_Case] asks for on each side and which no inversion
       of [type_Case] recovers. *)
    typing Σ Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
      mdecl idecl p.(pindices)
      (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
      mdecl idecl (case_predicate_term ci mdecl idecl p) brs ->
    certified_derivation (nj_whne Γ (tCase ci p c brs)) ->
    certified_derivation (nj_args Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope mdecl idecl p.(puinst))) nparams) ->
    certified_derivation (nj_context Γ
      (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
    certified_derivation (nj_type
      (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
      p.(preturn) nret ps) ->
    certified_derivation (nj_branches Γ ci mdecl idecl p 0
      idecl.(ind_ctors) brs nbs) ->
    certified_derivation (nj_type_whnf Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sI) ->
    certified_derivation (nj_neutral Γ c nc Tc si) ->
    certified_derivation (nj_type Γ Tc nTc si) ->
    normal_form_eqb Σ nI nTc = true ->
    (* As at a projection: the scrutinee is matched on, so its own type is an
       applied INDUCTIVE at a comparable sort. *)
    (match Tc with tInd _ _ _ => True | _ => False end) ->
    normal_sort_eqb Σ si sI = true ->
    certified_derivation (nj_neutral Γ (tCase ci p c brs)
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
        (normal_instance p.(puinst)) nparams nctx nret nbs nc nfNil)
      (case_result_type ci mdecl idecl p p.(pindices) c) ps)
| dn_neutral_case_irrel Γ ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs)
    nl nr nparams nctx nret nbs nc nI ps :
    certified_derivation (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
    certified_derivation (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
    normal_case_guard Σ (ic_cdecl d) nl nr = false ->
    (* The same premises [type_Case] carries beside the walks, for the same
       reason as in the two rules that surround this one: [cumul_Case] asks for
       them on each side, and no inversion of [type_Case] recovers them.  The
       record [irrelevant_case_data] carries the typing of the node and of the
       scrutinee, but not these two. *)
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
      d.(ic_mdecl) d.(ic_idecl) p.(pindices)
      (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
      d.(ic_mdecl) d.(ic_idecl)
      (case_predicate_term ci d.(ic_mdecl) d.(ic_idecl) p) brs ->
    certified_derivation (nj_args Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams) ->
    certified_derivation (nj_context Γ
      (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) nctx) ->
    certified_derivation (nj_type
      (Γ ,,, case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)
      p.(preturn) nret ps) ->
    certified_derivation (nj_branches Γ ci d.(ic_mdecl) d.(ic_idecl) p 0
      [d.(ic_cdecl)] [d.(ic_branch)] nbs) ->
    certified_derivation (nj_normal Γ c nc
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp) ->
    certified_derivation (nj_neutral Γ (tCase ci p c brs)
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
        (normal_instance p.(puinst)) nparams nctx nret nbs nc
        (nfCons nl (nfCons nr nfNil)))
      (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p p.(pindices) c) ps)
| dn_neutral_case_empty Γ ci p c mdecl idecl ps
    nparams nctx nret nc nI :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_ctors) = [] -> idecl.(ind_relevance) = Irrelevant ->
    typing Σ Γ (tCase ci p c [])
      (case_result_type ci mdecl idecl p p.(pindices) c) ->
    (* The same premises [type_Case] carries beside the walks, for the same
       reason as in the rule above: the congruence asks for them on each
       side, and no inversion of [type_Case] recovers them. *)
    typing Σ Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
      mdecl idecl p.(pindices)
      (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
      mdecl idecl (case_predicate_term ci mdecl idecl p) [] ->
    certified_derivation (nj_args Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope mdecl idecl p.(puinst))) nparams) ->
    certified_derivation (nj_context Γ
      (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
    certified_derivation (nj_type
      (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
      p.(preturn) nret ps) ->
    certified_derivation (nj_normal Γ c nc
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp) ->
    certified_derivation (nj_neutral Γ (tCase ci p c [])
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
        (normal_instance p.(puinst)) nparams nctx nret nfNil nc nfNil)
      (case_result_type ci mdecl idecl p p.(pindices) c) ps)
| dn_neutral_fix Γ mfix idx decl args A nds nargs s :
    nth_error mfix idx = Some decl ->
    typing Σ Γ (mkApps (tFix mfix idx) args) A ->
    typing Σ Γ A (tSort s) ->
    (* The premises [type_Fix] carries about the block itself, which
       [cumul_Fix] asks for on each side.  The typing above is of the
       APPLICATION, so no inversion of it recovers them, exactly as for a
       case, and the guard condition and the fixpoint check are transportable
       along nothing. *)
    fix_guard Σ Γ mfix ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    wf_fixpoint Σ mfix ->
    certified_derivation (nj_whne Γ (mkApps (tFix mfix idx) args)) ->
    certified_derivation (nj_mfix Γ (fix_context mfix) mfix nds) ->
    certified_derivation (nj_spine Γ (tFix mfix idx) decl.(dtype) args nargs A) ->
    certified_derivation (nj_neutral Γ (mkApps (tFix mfix idx) args)
      (nfFix idx nds nargs) A s)
| dn_neutral_red Γ t A A' s n :
    certified_derivation (nj_neutral Γ t n A s) ->
    certified_derivation (nj_red_type Γ A A' s) ->
    typing Σ Γ A' (tSort s) ->
    certified_derivation (nj_neutral Γ t n A' s)

| dn_spine_nil Γ h T : certified_derivation (nj_spine Γ h T [] nfNil T)
(* The incoming head type and the stored product annotation have separate
   typing premises. Each spine step continues at the codomain of the product
   the incoming type reduces to, as an algorithm that infers the head's type
   computes it, so the argument is also certified at that product's domain. *)
| dn_spine_cons Γ h a args nA nB narg nargs T' T nT sT na' sA' sB' A' B' nA' narg' :
    typing Σ Γ h T ->
    typing Σ Γ h (tProd a.(aa_name) a.(aa_sdom) a.(aa_scod)
                    a.(aa_dom) a.(aa_cod)) ->
    certified_derivation (nj_type Γ a.(aa_dom) nA a.(aa_sdom)) ->
    certified_derivation (nj_type (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
      a.(aa_cod) nB a.(aa_scod)) ->
    certified_derivation (nj_normal Γ a.(aa_arg) narg a.(aa_dom) nA a.(aa_sdom)) ->
    certified_derivation (nj_red_type Γ T (tProd na' sA' sB' A' B') sT) ->
    certified_derivation (nj_type Γ A' nA' sA') ->
    certified_derivation (nj_normal Γ a.(aa_arg) narg' A' nA' sA') ->
    typing Σ Γ (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)
      h a.(aa_arg)) (B'{0 := a.(aa_arg)}) ->
    certified_derivation (nj_spine Γ
      (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)
        h a.(aa_arg))
      (B'{0 := a.(aa_arg)}) args nargs T') ->
    normal_sort_eqb Σ sT
      (Sort.sort_of_product a.(aa_sdom) a.(aa_scod)) = true ->
    certified_derivation (nj_type Γ T nT sT) ->
    certified_derivation (nj_spine Γ h T
      (a :: args)
      (nfCons (nfArg a.(aa_name).(binder_relevance)
        a.(aa_sdom) a.(aa_scod) nA nB narg) nargs) T')
(* A spine's result type is read off the products its incoming types reduce to. *)

(* Saturated inductive and constructor nodes carry plain arguments, so their
   normal forms follow the declared telescope, including let entries. *)
| dn_args_nil Γ : certified_derivation (nj_args Γ [] [] nfNil)
| dn_args_ass Γ na s A a args Δ nA na' nargs :
    certified_derivation (nj_type Γ A nA s) ->
    certified_derivation (nj_normal Γ a na' A nA s) ->
    certified_derivation (nj_args Γ args (subst_telescope [a] 0 Δ) nargs) ->
    certified_derivation (nj_args Γ (a :: args) (vass na s A :: Δ)
      (nfCons na' nargs))
| dn_args_def Γ na s b A args Δ nargs :
    certified_derivation (nj_args Γ args (subst_telescope [b] 0 Δ) nargs) ->
    certified_derivation (nj_args Γ args (vdef na s b A :: Δ) nargs)

| dn_context_nil Γ : certified_derivation (nj_context Γ [] nfNil)
| dn_context_assum Γ Δ na s A nΔ nA :
    certified_derivation (nj_context Γ Δ nΔ) ->
    certified_derivation (nj_type (Γ ,,, Δ) A nA s) ->
    certified_derivation (nj_context Γ (vass na s A :: Δ)
      (nfCons (nfAssum na.(binder_relevance) s nA) nΔ))
| dn_context_def Γ Δ na s b A nΔ nA nb :
    certified_derivation (nj_context Γ Δ nΔ) ->
    certified_derivation (nj_type (Γ ,,, Δ) A nA s) ->
    certified_derivation (nj_normal (Γ ,,, Δ) b nb A nA s) ->
    certified_derivation (nj_context Γ (vdef na s b A :: Δ)
      (nfCons (nfDef na.(binder_relevance) s nA nb) nΔ))
| dn_branches_nil Γ ci mdecl idecl p k :
    certified_derivation (nj_branches Γ ci mdecl idecl p k [] [] nfNil)
| dn_branches_cons Γ ci mdecl idecl p k cdecl ctors br brs
    s nctx nty nb nbs :
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
      (case_predicate_term ci mdecl idecl p) k cdecl in
    certified_derivation (nj_context Γ cbty.1 nctx) ->
    certified_derivation (nj_type (Γ ,,, cbty.1) cbty.2 nty s) ->
    certified_derivation (nj_normal (Γ ,,, cbty.1) br.(bbody) nb cbty.2 nty s) ->
    certified_derivation (nj_branches Γ ci mdecl idecl p (S k) ctors brs nbs) ->
    certified_derivation (nj_branches Γ ci mdecl idecl p k
      (cdecl :: ctors) (br :: brs)
      (nfCons (nfBranch nctx nty nb) nbs))
| dn_mfix_nil Γ Ξ : certified_derivation (nj_mfix Γ Ξ [] nfNil)
| dn_mfix_cons Γ Ξ d ds nty nty_lift nb nds :
    certified_derivation (nj_type Γ d.(dtype) nty d.(dsort)) ->
    certified_derivation (nj_normal (Γ ,,, Ξ) d.(dbody) nb
      (lift0 #|Ξ| d.(dtype)) nty_lift d.(dsort)) ->
    certified_derivation (nj_mfix Γ Ξ ds nds) ->
    certified_derivation (nj_mfix Γ Ξ (d :: ds)
      (nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg)
        d.(dsort) nty nb) nds)).

Derive Signature for certified_derivation.
End Derivations.

Definition whred1 {cf : checker_flags} Σ Γ t u :=
  @certified_derivation cf Σ (nj_step Γ t u).
Definition whred {cf : checker_flags} Σ Γ t u :=
  @certified_derivation cf Σ (nj_red Γ t u).
Definition whne {cf : checker_flags} Σ Γ t :=
  @certified_derivation cf Σ (nj_whne Γ t).
Definition whnf {cf : checker_flags} Σ Γ t :=
  @certified_derivation cf Σ (nj_whnf Γ t).
Definition deep_type {cf : checker_flags} Σ Γ A nA s :=
  @certified_derivation cf Σ (nj_type Γ A nA s).
Definition deep_type_whnf {cf : checker_flags} Σ Γ A nA s :=
  @certified_derivation cf Σ (nj_type_whnf Γ A nA s).
Definition deep_normal {cf : checker_flags} Σ Γ t n A nA s :=
  @certified_derivation cf Σ (nj_normal Γ t n A nA s).
Definition deep_normal_whnf {cf : checker_flags} Σ Γ t n A nA s :=
  @certified_derivation cf Σ (nj_normal_whnf Γ t n A nA s).
Definition deep_neutral {cf : checker_flags} Σ Γ t n A s :=
  @certified_derivation cf Σ (nj_neutral Γ t n A s).
Definition deep_spine {cf : checker_flags} Σ Γ h T args n T' :=
  @certified_derivation cf Σ (nj_spine Γ h T args n T').
Definition deep_args {cf : checker_flags} Σ Γ args Δ n :=
  @certified_derivation cf Σ (nj_args Γ args Δ n).
Definition deep_red_type {cf : checker_flags} Σ Γ A A' s :=
  @certified_derivation cf Σ (nj_red_type Γ A A' s).
Definition deep_red_term {cf : checker_flags} Σ Γ t t' A s :=
  @certified_derivation cf Σ (nj_red_term Γ t t' A s).
Definition deep_context {cf : checker_flags} Σ Γ Δ n :=
  @certified_derivation cf Σ (nj_context Γ Δ n).
Definition deep_branches {cf : checker_flags} Σ Γ ci mdecl idecl p k ctors brs n :=
  @certified_derivation cf Σ (nj_branches Γ ci mdecl idecl p k ctors brs n).
Definition deep_mfix {cf : checker_flags} Σ Γ Ξ defs n :=
  @certified_derivation cf Σ (nj_mfix Γ Ξ defs n).

(** The same pair of deep type forms decides whether an irrelevant singleton
    case takes its iota step or remains weak-head neutral.  The scrutinee is
    not normalized to make this decision. *)
Definition irrelevant_case_guard_decision {cf : checker_flags}
    (Σ : global_env_ext) (Γ : context) ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) nl nr
    (hl : deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort)) :
  whred1 Σ Γ (tCase ci p c brs) (ic_reduct d) +
  whne Σ Γ (tCase ci p c brs).
Proof.
  destruct (normal_case_guard Σ (ic_cdecl d) nl nr) eqn:h.
  - left. eapply dn_iota_irrel; eassumption.
  - right. eapply dn_whne_case_irrel; eassumption.
Defined.

Definition normalization_boundary {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_normal Γ _ _ A nA s => deep_type Σ Γ A nA s
  | nj_normal_whnf Γ _ _ A nA s => deep_type_whnf Σ Γ A nA s
  | _ => unit
  end.

Lemma normal_derivation_boundary {cf : checker_flags} Σ j
    (h : certified_derivation Σ j) : normalization_boundary Σ j.
Proof.
  induction h; cbn [normalization_boundary] in *; try exact tt;
    unfold deep_type, deep_type_whnf in *;
    eauto using dn_type_red, dn_type_sort, dn_type_prod, dn_type_ind.
Qed.

Lemma deep_normal_boundary {cf : checker_flags} Σ Γ t n A nA s :
  deep_normal Σ Γ t n A nA s -> deep_type Σ Γ A nA s.
Proof. exact (normal_derivation_boundary Σ (nj_normal Γ t n A nA s)). Qed.

Lemma deep_normal_whnf_boundary {cf : checker_flags} Σ Γ t n A nA s :
  deep_normal_whnf Σ Γ t n A nA s -> deep_type_whnf Σ Γ A nA s.
Proof. exact (normal_derivation_boundary Σ (nj_normal_whnf Γ t n A nA s)). Qed.

Definition normalization_type_sorting {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_red_type Γ A _ s | nj_type Γ A _ s | nj_type_whnf Γ A _ s =>
      typing Σ Γ A (tSort s)
  | _ => unit
  end.

Lemma normal_derivation_type_sorting {cf : checker_flags} Σ j
    (h : certified_derivation Σ j) : normalization_type_sorting Σ j.
Proof.
  induction h; cbn [normalization_type_sorting] in *; try exact tt; assumption.
Qed.

Lemma deep_type_has_type {cf : checker_flags} Σ Γ A nA s :
  deep_type Σ Γ A nA s -> typing Σ Γ A (tSort s).
Proof. exact (normal_derivation_type_sorting Σ (nj_type Γ A nA s)). Qed.

Definition normalization_typing {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_normal Γ t _ A _ _ | nj_normal_whnf Γ t _ A _ _ => typing Σ Γ t A
  | nj_neutral Γ t _ A _ => typing Σ Γ t A
  | nj_args Γ args Δ _ => ctx_inst (typing Σ) Γ args Δ
  | _ => unit
  end.

Lemma normal_derivation_typing {cf : checker_flags} (Σ : global_env_ext)
    j (h : certified_derivation Σ j) : normalization_typing Σ j.
Proof.
  induction h; cbn [normalization_typing] in *; try exact tt; try assumption.
  - inversion h1; subst. inversion h2; subst.
    eapply type_Cumul; [eassumption | eassumption |].
    eapply cumul_Sym. eassumption.
  - eapply type_Rel; [eapply typing_wf_local; eassumption | eassumption].
  - exact (@ic_case_typing cf Σ Γ ci p c brs d).
  - inversion h2; subst.
    eapply type_Cumul; [exact IHh1 | exact t0 | eassumption].
  - constructor.
  - econstructor; eassumption.
  - econstructor; eassumption.
Qed.

(** The head's neutral certificate types it at [Tf]; the conversion
    premise transports that typing to the product stored on the application. *)
Lemma neutral_app_function_typing {cf : checker_flags} {Σ Γ na sA sB A B f nf Tf S nB} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  deep_neutral Σ Γ f nf Tf S ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  cumulSpec0 typing Σ Γ Conv Tf (tProd na sA sB A B)
    (tSort (Sort.sort_of_product sA sB)) ->
  typing Σ Γ f (tProd na sA sB A B).
Proof.
  intros binder head codomain compatible.
  eapply type_Cumul.
  - exact (normal_derivation_typing Σ _ head).
  - eapply type_Prod; [exact binder|].
    exact (deep_type_has_type Σ _ _ _ _ codomain).
  - exact compatible.
Qed.

(** Transport the neutral scrutinee's typing along the stored conversion. *)
Lemma neutral_proj_scrutinee_typing {cf : checker_flags} {Σ Γ p u params c nc Tc src nI sr} :
  deep_neutral Σ Γ c nc Tc src ->
  deep_type Σ Γ (tInd p.(proj_ind) u params) nI sr ->
  cumulSpec0 typing Σ Γ Conv Tc (tInd p.(proj_ind) u params) (tSort sr) ->
  typing Σ Γ c (tInd p.(proj_ind) u params).
Proof.
  intros head target compatible.
  eapply type_Cumul.
  - exact (normal_derivation_typing Σ _ head).
  - exact (deep_type_has_type Σ _ _ _ _ target).
  - exact compatible.
Qed.

Theorem deep_normal_soundness {cf : checker_flags} (Σ : global_env_ext)
    Γ t n A nA s :
  deep_normal Σ Γ t n A nA s -> typing Σ Γ t A.
Proof.
  exact (normal_derivation_typing Σ (nj_normal Γ t n A nA s)).
Qed.

(** Normalize any typed term at a supplied sort of its type. *)
Class DeepNormalizationIn {cf : checker_flags} (Σ : global_env_ext) := {
  deep_type_normalization_in : forall Γ t A s,
    typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
    { nA : normal_form & { n : normal_form &
      deep_normal Σ Γ t n A nA s } }
}.

Arguments deep_type_normalization_in {cf Σ _ Γ t A s} _ _.

End TypingCertificates.
