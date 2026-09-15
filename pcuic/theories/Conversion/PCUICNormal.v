(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping PCUICEquality PCUICGlobalEnv
  PCUICOnFreeVars PCUICClosedTyp PCUICContextConversionTyp.
From MetaRocq.PCUIC Require Export PCUICNormalForms.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

(** Weak-head reduction and deep normalization, mutually.

    Reference: Felicissimo et al., "Consolidating Equality in a Proof
    Irrelevant Universe", section 4.1 and Figure 4:
    https://inria.hal.science/hal-05688985v1/document.

    An irrelevant singleton match inspects the deep normal forms of its
    return type and its unique branch type. Equal forms enable reduction;
    unequal forms make the match neutral. Neither rule inspects or normalizes
    the proof scrutinee. Ordinary case congruence and cofix unfolding are
    restricted to relevant scrutinees, so they cannot compete with this test.

    The negative premise is a boolean comparison of finite syntax, never a
    negation of this mutually defined judgment or an oracle for conversion.
    Universe atoms are compared modulo the environment's constraints.

    As in the artifact's [NKind], type normalization ([nj_type], [nj_type_whnf])
    is distinct from term normalization ([nj_normal], [nj_normal_whnf]). The
    latter carries both the term normal form and the expected type normal
    form, with their sort. [normal_derivation_boundary] recovers the type
    normalization derivation from any term normalization derivation.

    This file supplies the new presentation and local decision machinery.
    PCUICAlgoConvHybrid uses it for algorithmic conversion; the Hybrid*
    modules begin its conditional soundness and completeness proofs. The
    previous metatheory is explicitly over PCUICNormalLegacy.
    PCUICNormalReduction proves active raw-step determinism from environment
    well-formedness, and weak-head uniqueness under local deep-test consistency.
    General deep soundness/completeness, uniqueness of deep comparison
    forms and injective-renaming stability remain open. Disequality of deep
    forms is NOT preserved by an arbitrary variable-identifying renaming. *)

Local Open Scope type_scope.

(** Operational relevance is read from a fixed declaration, independently of
    the type chosen for a scrutinee. [ci_relevance] instead describes the
    motive's result. Failed lookups enable neither relevant nor irrelevant
    elimination. *)
Definition inductive_relevance (Σ : global_env_ext) (ind : inductive) : option relevance :=
  option_map (fun decl => decl.2.(ind_relevance))
    (lookup_inductive_gen (lookup_env Σ.1) ind).

(** As in [check_one_fix], let entries are smashed before indexing the
    recursive argument. Retain the full inductive reference, not just its
    mutual block. Neither the fixpoint's result relevance nor the argument's
    possibly noncanonical assigned type is used here. *)
Definition fix_recursive_inductive (mfix : mfixpoint term) (idx : nat) : option inductive :=
  match nth_error mfix idx with
  | Some decl =>
    let '(ctx, _) := decompose_prod_assum [] decl.(dtype) in
    match nth_error (List.rev (smash_context [] ctx)) decl.(rarg) with
    | Some arg => option_map fst (destInd (decompose_app arg.(decl_type)).1)
    | None => None
    end
  | None => None
  end.

Definition fix_relevance (Σ : global_env_ext) (mfix : mfixpoint term) (idx : nat)
    : option relevance :=
  match fix_recursive_inductive mfix idx with
  | Some ind => inductive_relevance Σ ind
  | None => None
  end.

Definition case_predicate_term ci mdecl idecl (p : predicate term) :=
  it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn).

Definition case_result_type ci mdecl idecl p indices c :=
  mkApps (case_predicate_term ci mdecl idecl p) (indices ++ [c]).

Definition case_branch_result ci mdecl idecl p br cdecl :=
  case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_predicate_term ci mdecl idecl p) 0 cdecl.

Definition case_comparison_left ci mdecl idecl p br cdecl indices c :=
  lift0 #|(case_branch_result ci mdecl idecl p br cdecl).1|
    (case_result_type ci mdecl idecl p indices c).

(** The well-typed singleton-elimination situation, before deciding the
    conversion side condition. In particular, this record contains neither
    a conversion proof between the two types nor its negation. Both lists
    are explicitly singletons; merely finding their zeroth element does not
    express uniqueness. The sortings are the preconditions for normalization.
    [case_comparison_left] lives under the BRANCH context, as in cumul_iota_irrel.
    [ic_relevance] is the operational selector; [ic_irrelevant] remains a
    typing certificate for the unchanged declarative iota rule. *)
Record irrelevant_case_data {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (ci : case_info) (p : predicate term) (c : term)
    (brs : list (branch term)) : Type := {
  ic_mdecl : mutual_inductive_body;
  ic_idecl : one_inductive_body;
  ic_cdecl : constructor_body;
  ic_indices : list term;
  ic_branch : branch term;
  ic_sort : sort;
  ic_declared : declared_inductive Σ ci.(ci_ind) ic_mdecl ic_idecl;
  ic_relevance : inductive_relevance Σ ci.(ci_ind) = Some Irrelevant;
  ic_elimination : forall s, is_allowed_elimination ic_idecl.(ind_kelim) s;
  ic_scrutinee : typing Σ Γ c
    (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ ic_indices));
  ic_irrelevant : is_irrelevant typing Σ Γ
    (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ ic_indices));
  ic_one_constructor : ic_idecl.(ind_ctors) = [ic_cdecl];
  ic_one_branch : brs = [ic_branch];
  ic_case_typing : typing Σ Γ (tCase ci p c brs)
    (case_result_type ci ic_mdecl ic_idecl p ic_indices c);
  ic_context_wf : wf_local Σ
    (Γ ,,, (case_branch_result ci ic_mdecl ic_idecl p ic_branch ic_cdecl).1);
  ic_left_typing : typing Σ
    (Γ ,,, (case_branch_result ci ic_mdecl ic_idecl p ic_branch ic_cdecl).1)
    (case_comparison_left ci ic_mdecl ic_idecl p ic_branch ic_cdecl ic_indices c)
    (tSort ic_sort);
  ic_right_typing : typing Σ
    (Γ ,,, (case_branch_result ci ic_mdecl ic_idecl p ic_branch ic_cdecl).1)
    (case_branch_result ci ic_mdecl ic_idecl p ic_branch ic_cdecl).2
    (tSort ic_sort)
}.

Arguments ic_mdecl {cf Σ Γ ci p c brs} _.
Arguments ic_idecl {cf Σ Γ ci p c brs} _.
Arguments ic_cdecl {cf Σ Γ ci p c brs} _.
Arguments ic_indices {cf Σ Γ ci p c brs} _.
Arguments ic_branch {cf Σ Γ ci p c brs} _.
Arguments ic_sort {cf Σ Γ ci p c brs} _.
Arguments ic_declared {cf Σ Γ ci p c brs} _.
Arguments ic_relevance {cf Σ Γ ci p c brs} _.
Arguments ic_elimination {cf Σ Γ ci p c brs} _ _.
Arguments ic_scrutinee {cf Σ Γ ci p c brs} _.
Arguments ic_irrelevant {cf Σ Γ ci p c brs} _.
Arguments ic_one_constructor {cf Σ Γ ci p c brs} _.
Arguments ic_one_branch {cf Σ Γ ci p c brs} _.
Arguments ic_case_typing {cf Σ Γ ci p c brs} _.
Arguments ic_context_wf {cf Σ Γ ci p c brs} _.
Arguments ic_left_typing {cf Σ Γ ci p c brs} _.
Arguments ic_right_typing {cf Σ Γ ci p c brs} _.

Section CaseData.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}
  {ci : case_info} {p : predicate term} {c : term} {brs : list (branch term)}.
Context (d : irrelevant_case_data Σ Γ ci p c brs).

Definition ic_context :=
  Γ ,,, (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
    d.(ic_branch) d.(ic_cdecl)).1.
Definition ic_left := case_comparison_left ci d.(ic_mdecl) d.(ic_idecl) p
  d.(ic_branch) d.(ic_cdecl) d.(ic_indices) c.
Definition ic_right := (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
  d.(ic_branch) d.(ic_cdecl)).2.
Definition ic_reduct :=
  let cbty := case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
    d.(ic_branch) d.(ic_cdecl) in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let arguments := List.rev (make_projections ci_br c p.(pparams) p.(puinst)
    p.(pcontext) (cstr_branch_context ci.(ci_ind) d.(ic_mdecl) d.(ic_cdecl))
    cbty.1 cbty.1) in
  iota_red 0 p arguments d.(ic_branch).
End CaseData.

(** One indexed inductive makes every recursive normalization premise
    strictly positive, including the premises in reduction and neutrality. *)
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
| nj_spine (Γ : context) (T : term) (args : list term) (n : normal_form) (T' : term)
| nj_context (Γ Δ : context) (n : normal_form)
| nj_branches (Γ : context) (ci : case_info) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) (p : predicate term) (k : nat)
    (ctors : list constructor_body) (brs : list (branch term)) (n : normal_form)
| nj_mfix (Γ Ξ : context) (defs : mfixpoint term) (n : normal_form).

Derive NoConfusion for normalization_judgment.

Definition isFixApp (t : term) : bool :=
  match head t with tFix _ _ => true | _ => false end.

Section Derivations.
Context {cf : checker_flags} (Σ : global_env_ext).

Inductive normal_derivation : normalization_judgment -> Type :=
(* Weak-head reduction. *)
| dn_beta Γ na A b a :
    normal_derivation (nj_step Γ (tApp (tLambda na A b) a) (b {0 := a}))
| dn_zeta Γ na b B t :
    normal_derivation (nj_step Γ (tLetIn na b B t) (t {0 := b}))
| dn_rel Γ i body :
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    normal_derivation (nj_step Γ (tRel i) (lift0 (S i) body))
| dn_delta Γ c decl body u :
    declared_constant Σ c decl -> decl.(cst_body) = Some body ->
    normal_derivation (nj_step Γ (tConst c u) (subst_instance u body))
| dn_iota Γ ci k u args p brs br indices :
    typing Σ Γ (mkApps (tConstruct ci.(ci_ind) k u) args)
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    nth_error brs k = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    normal_derivation (nj_step Γ (tCase ci p (mkApps (tConstruct ci.(ci_ind) k u) args) brs)
      (iota_red ci.(ci_npar) p args br))
| dn_iota_irrel Γ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
    normal_derivation (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
    normal_derivation (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
    normal_form_eqb Σ nl nr = true ->
    normal_derivation (nj_step Γ (tCase ci p c brs) (ic_reduct d))
| dn_cofix_case Γ ci p mfix idx args narg fn brs T :
    typing Σ Γ (mkApps (tCoFix mfix idx) args) T ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant -> unfold_cofix mfix idx = Some (narg, fn) ->
    normal_derivation (nj_step Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs)
      (tCase ci p (mkApps fn args) brs))
| dn_cofix_proj Γ p mfix idx args narg fn :
    unfold_cofix mfix idx = Some (narg, fn) ->
    normal_derivation (nj_step Γ (tProj p (mkApps (tCoFix mfix idx) args))
      (tProj p (mkApps fn args)))
| dn_proj Γ p args u arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    normal_derivation (nj_step Γ (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) arg)
| dn_fix Γ mfix idx args a narg fn Targ :
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
    fix_relevance Σ mfix idx = Some Relevant ->
    (* Typing certificate consumed by the declarative [cumul_fix] rule. *)
    isConstruct_app a = true -> typing Σ Γ a Targ -> is_relevant typing Σ Γ Targ ->
    normal_derivation (nj_step Γ (tApp (mkApps (tFix mfix idx) args) a)
      (mkApps fn (args ++ [a])))
| dn_fix_arg Γ mfix idx args a a' narg fn Targ :
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
    typing Σ Γ a Targ -> fix_relevance Σ mfix idx = Some Relevant ->
    normal_derivation (nj_step Γ a a') ->
    normal_derivation (nj_step Γ (tApp (mkApps (tFix mfix idx) args) a)
      (tApp (mkApps (tFix mfix idx) args) a'))
| dn_app Γ f f' a : normal_derivation (nj_step Γ f f') ->
    normal_derivation (nj_step Γ (tApp f a) (tApp f' a))
| dn_case Γ ci p c c' brs T :
    typing Σ Γ c T -> inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    normal_derivation (nj_step Γ c c') ->
    normal_derivation (nj_step Γ (tCase ci p c brs) (tCase ci p c' brs))
| dn_proj_c Γ p c c' : normal_derivation (nj_step Γ c c') ->
    normal_derivation (nj_step Γ (tProj p c) (tProj p c'))
| dn_red_refl Γ t : normal_derivation (nj_red Γ t t)
| dn_red_step Γ t u v :
    normal_derivation (nj_step Γ t u) -> normal_derivation (nj_red Γ u v) ->
    normal_derivation (nj_red Γ t v)

(* Weak-head neutrals. There is deliberately no unconditional case rule. *)
| dn_whne_rel Γ i :
    option_map decl_body (nth_error Γ i) = Some None ->
    normal_derivation (nj_whne Γ (tRel i))
| dn_whne_const Γ c u decl :
    declared_constant Σ c decl -> decl.(cst_body) = None ->
    normal_derivation (nj_whne Γ (tConst c u))
| dn_whne_app Γ f a :
    normal_derivation (nj_whne Γ f) -> isFixApp f = false ->
    normal_derivation (nj_whne Γ (tApp f a))
| dn_whne_fix_undef Γ mfix idx args : unfold_fix mfix idx = None ->
    normal_derivation (nj_whne Γ (mkApps (tFix mfix idx) args))
| dn_whne_fix_short Γ mfix idx args narg fn :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = None ->
    normal_derivation (nj_whne Γ (mkApps (tFix mfix idx) args))
| dn_whne_fix_stuck Γ mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
    normal_derivation (nj_whne Γ a) ->
    normal_derivation (nj_whne Γ (mkApps (tFix mfix idx) args))
| dn_whne_fix_irrel Γ mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
    fix_relevance Σ mfix idx = Some Irrelevant ->
    normal_derivation (nj_whne Γ (mkApps (tFix mfix idx) args))
| dn_whne_case Γ ci p c brs T :
    typing Σ Γ c T -> inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    normal_derivation (nj_whne Γ c) ->
    normal_derivation (nj_whne Γ (tCase ci p c brs))
| dn_whne_case_irrel Γ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
    normal_derivation (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
    normal_derivation (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
    normal_form_eqb Σ nl nr = false ->
    normal_derivation (nj_whne Γ (tCase ci p c brs))
| dn_whne_case_empty Γ ci p c mdecl idecl indices :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_ctors) = [] ->
    typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
    normal_derivation (nj_whne Γ (tCase ci p c []))
| dn_whne_proj Γ p c : normal_derivation (nj_whne Γ c) ->
    normal_derivation (nj_whne Γ (tProj p c))

| dn_whnf_ne Γ t : normal_derivation (nj_whne Γ t) -> normal_derivation (nj_whnf Γ t)
| dn_whnf_sort Γ s : normal_derivation (nj_whnf Γ (tSort s))
| dn_whnf_prod Γ na A B : normal_derivation (nj_whnf Γ (tProd na A B))
| dn_whnf_lambda Γ na A t : normal_derivation (nj_whnf Γ (tLambda na A t))
| dn_whnf_ind Γ i u args : normal_derivation (nj_whnf Γ (mkApps (tInd i u) args))
| dn_whnf_construct Γ i k u args :
    normal_derivation (nj_whnf Γ (mkApps (tConstruct i k u) args))
| dn_whnf_cofix Γ mfix idx args :
    normal_derivation (nj_whnf Γ (mkApps (tCoFix mfix idx) args))

(* Typed reductions, corresponding to [RedTy]/[RedTm] in the artifact.
   Their conversion decorations do not compare the two types tested by a match.
   Explicit sorting premises avoid requiring the deferred validity theorem. *)
| dn_red_type Γ A A' s :
    typing Σ Γ A (tSort s) ->
    normal_derivation (nj_red Γ A A') -> normal_derivation (nj_whnf Γ A') ->
    cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
    normal_derivation (nj_red_type Γ A A' s)
| dn_red_term Γ t t' A s :
    typing Σ Γ A (tSort s) -> typing Σ Γ t A ->
    normal_derivation (nj_red Γ t t') -> normal_derivation (nj_whnf Γ t') ->
    cumulSpec0 typing Σ Γ Conv t t' A ->
    normal_derivation (nj_red_term Γ t t' A s)

(* Normalization of types, distinct from normalization of their inhabitants. *)
| dn_type_red Γ A A' nA s :
    normal_derivation (nj_red_type Γ A A' s) ->
    normal_derivation (nj_type_whnf Γ A' nA s) ->
    normal_derivation (nj_type Γ A nA s)
| dn_type_sort Γ s S : typing Σ Γ (tSort s) (tSort S) ->
    normal_derivation (nj_type_whnf Γ (tSort s) (nfSort s) S)
| dn_type_prod Γ na A B s1 s2 S nA nB :
    typing Σ Γ (tProd na A B) (tSort S) ->
    normal_derivation (nj_type Γ A nA s1) ->
    normal_derivation (nj_type (Γ ,, vass na A) B nB s2) ->
    normal_derivation (nj_type_whnf Γ (tProd na A B)
      (nfProd na.(binder_relevance) nA nB) S)
| dn_type_ind Γ i u args mdecl idecl s S ns :
    declared_inductive Σ i mdecl idecl ->
    typing Σ Γ (mkApps (tInd i u) args) (tSort S) ->
    normal_derivation (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s)) ->
    normal_derivation (nj_type_whnf Γ (mkApps (tInd i u) args)
      (nfInd i (normal_instance u) ns) S)
| dn_type_neutral Γ A nA s :
    typing Σ Γ A (tSort s) -> normal_derivation (nj_whne Γ A) ->
    normal_derivation (nj_neutral Γ A nA (tSort s) (Sort.super s)) ->
    normal_derivation (nj_type_whnf Γ A nA s)

(* Term normalization carries [nA], the normal form of its expected type.
   Proofs are erased before attempting head reduction ([IrrelTm]). *)
| dn_normal_irrel Γ t A nA :
    typing Σ Γ t A -> normal_derivation (nj_type Γ A nA sProp) ->
    normal_derivation (nj_normal Γ t (nfProof nA) A nA sProp)
| dn_normal_red Γ t A t' A' s n nA :
    normal_derivation (nj_red_type Γ A A' s) ->
    normal_derivation (nj_red_term Γ t t' A' s) ->
    normal_derivation (nj_normal_whnf Γ t' n A' nA s) ->
    Sort.is_prop s = false ->
    normal_derivation (nj_normal Γ t n A nA s)
| dn_normal_sort Γ s S U :
    typing Σ Γ (tSort s) (tSort S) -> typing Σ Γ (tSort S) (tSort U) ->
    normal_derivation (nj_normal_whnf Γ (tSort s) (nfSort s)
      (tSort S) (nfSort S) U)
| dn_normal_prod Γ na A B s1 s2 S U nA nB :
    typing Σ Γ (tProd na A B) (tSort S) ->
    typing Σ Γ (tSort S) (tSort U) ->
    normal_derivation (nj_type Γ A nA s1) ->
    normal_derivation (nj_type (Γ ,, vass na A) B nB s2) ->
    normal_derivation (nj_normal_whnf Γ (tProd na A B)
      (nfProd na.(binder_relevance) nA nB) (tSort S) (nfSort S) U)
| dn_normal_fun Γ na f A B s1 s2 S nA nB nf :
    typing Σ Γ f (tProd na A B) ->
    typing Σ Γ (tProd na A B) (tSort S) ->
    normal_derivation (nj_type Γ A nA s1) ->
    normal_derivation (nj_type (Γ ,, vass na A) B nB s2) ->
    normal_derivation (nj_normal (Γ ,, vass na A)
      (tApp (lift0 1 f) (tRel 0)) nf B nB s2) ->
    normal_derivation (nj_normal_whnf Γ f
      (nfLambda na.(binder_relevance) nA nB nf) (tProd na A B)
      (nfProd na.(binder_relevance) nA nB) S)
| dn_normal_ind Γ i u args mdecl idecl s S U ns :
    declared_inductive Σ i mdecl idecl ->
    typing Σ Γ (mkApps (tInd i u) args) (tSort S) ->
    typing Σ Γ (tSort S) (tSort U) ->
    normal_derivation (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s)) ->
    normal_derivation (nj_normal_whnf Γ (mkApps (tInd i u) args)
      (nfInd i (normal_instance u) ns) (tSort S) (nfSort S) U)
| dn_normal_construct Γ i k u args mdecl idecl cdecl v params T ns nI s :
    declared_constructor Σ (i,k) mdecl idecl cdecl -> idecl.(ind_projs) = [] ->
    typing Σ Γ (mkApps (tConstruct i k u) args) (mkApps (tInd i v) params) ->
    normal_derivation (nj_type_whnf Γ (mkApps (tInd i v) params) nI s) ->
    normal_derivation (nj_spine Γ (type_of_constructor mdecl cdecl (i,k) u) args ns T) ->
    normal_derivation (nj_normal_whnf Γ (mkApps (tConstruct i k u) args)
      (nfConstruct i k (normal_instance u) ns) (mkApps (tInd i v) params) nI s)
| dn_normal_record Γ t p mdecl idecl cdecl pdecl u args ns nI s :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    typing Σ Γ t (mkApps (tInd p.(proj_ind) u) args) ->
    normal_derivation (nj_type_whnf Γ (mkApps (tInd p.(proj_ind) u) args) nI s) ->
    normal_derivation (nj_spine Γ (type_of_constructor mdecl cdecl (p.(proj_ind),0) u)
      (args ++ mapi (fun k _ => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k) t)
        idecl.(ind_projs)) ns (mkApps (tInd p.(proj_ind) u) args)) ->
    normal_derivation (nj_normal_whnf Γ t (nfConstruct p.(proj_ind) 0 (normal_instance u) ns)
      (mkApps (tInd p.(proj_ind) u) args) nI s)
| dn_normal_cofix Γ mfix idx decl args i u params mdecl idecl nds ns T nI s :
    nth_error mfix idx = Some decl -> declared_inductive Σ i mdecl idecl ->
    idecl.(ind_projs) = [] ->
    typing Σ Γ (mkApps (tCoFix mfix idx) args) (mkApps (tInd i u) params) ->
    normal_derivation (nj_type_whnf Γ (mkApps (tInd i u) params) nI s) ->
    normal_derivation (nj_mfix Γ (fix_context mfix) mfix nds) ->
    normal_derivation (nj_spine Γ decl.(dtype) args ns T) ->
    normal_derivation (nj_normal_whnf Γ (mkApps (tCoFix mfix idx) args)
      (nfCoFix idx nds ns) (mkApps (tInd i u) params) nI s)
| dn_normal_neutral Γ t A n nA s :
    normal_derivation (nj_type_whnf Γ A nA s) ->
    (match A with tProd _ _ _ => False | _ => True end) ->
    (forall i u args mdecl idecl, A = mkApps (tInd i u) args ->
      declared_inductive Σ i mdecl idecl -> idecl.(ind_projs) = []) ->
    normal_derivation (nj_neutral Γ t n A s) ->
    normal_derivation (nj_normal_whnf Γ t n A nA s)

(* Normalizing spines follows the declared telescope, including let entries. *)
| dn_spine_nil Γ T : normal_derivation (nj_spine Γ T [] nfNil T)
| dn_spine_cons Γ na A B a args n ns T nA s :
    normal_derivation (nj_normal Γ a n A nA s) ->
    normal_derivation (nj_spine Γ (B {0 := a}) args ns T) ->
    normal_derivation (nj_spine Γ (tProd na A B) (a :: args) (nfCons n ns) T)
| dn_spine_let Γ na b B T args ns T' :
    normal_derivation (nj_spine Γ (T {0 := b}) args ns T') ->
    normal_derivation (nj_spine Γ (tLetIn na b B T) args ns T')
| dn_spine_step Γ T U s args ns T' :
    typing Σ Γ T (tSort s) ->
    normal_derivation (nj_step Γ T U) ->
    cumulSpec0 typing Σ Γ Conv T U (tSort s) ->
    normal_derivation (nj_spine Γ U args ns T') ->
    normal_derivation (nj_spine Γ T args ns T')

(* Deep neutrals retain the types of dependent subterms. *)
| dn_neutral_rel Γ i A s :
    typing Σ Γ (tRel i) A -> normal_derivation (nj_whne Γ (tRel i)) ->
    typing Σ Γ A (tSort s) ->
    normal_derivation (nj_neutral Γ (tRel i) (nfRel i) A s)
| dn_neutral_const Γ c u A s :
    typing Σ Γ (tConst c u) A -> normal_derivation (nj_whne Γ (tConst c u)) ->
    typing Σ Γ A (tSort s) ->
    normal_derivation (nj_neutral Γ (tConst c u) (nfConst c (normal_instance u)) A s)
| dn_neutral_app Γ f a na A B s1 s2 S nf nA nB na' :
    normal_derivation (nj_whne Γ (tApp f a)) ->
    (* Fixpoint applications use [dn_neutral_fix] with the complete spine. *)
    isFixApp f = false ->
    normal_derivation (nj_neutral Γ f nf (tProd na A B) S) ->
    normal_derivation (nj_type Γ A nA s1) ->
    normal_derivation (nj_type (Γ ,, vass na A) B nB s2) ->
    normal_derivation (nj_normal Γ a na' A nA s1) ->
    normal_derivation (nj_neutral Γ (tApp f a) (nfApp nf nA nB na') (B {0 := a}) s2)
| dn_neutral_proj Γ p c u args mdecl idecl cdecl pdecl sr sf nr ns nc :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    (* The same parameter-count check as [type_Proj]. *)
    #|args| = mdecl.(ind_npars) ->
    normal_derivation (nj_whne Γ (tProj p c)) ->
    normal_derivation (nj_type Γ (mkApps (tInd p.(proj_ind) u) args) nr sr) ->
    normal_derivation (nj_type Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) ns sf) ->
    normal_derivation (nj_neutral Γ c nc (mkApps (tInd p.(proj_ind) u) args) sr) ->
    normal_derivation (nj_neutral Γ (tProj p c) (nfProj p nr ns nc)
      (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) sf)
| dn_neutral_case Γ ci p c brs mdecl idecl indices ps si np nctx nret nbs nc T :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    typing Σ Γ (tCase ci p c brs) (case_result_type ci mdecl idecl p indices c) ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    normal_derivation (nj_whne Γ (tCase ci p c brs)) ->
    normal_derivation (nj_spine Γ (idecl.(ind_type)@[p.(puinst)]) p.(pparams) np T) ->
    normal_derivation (nj_context Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
    normal_derivation (nj_type (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
      p.(preturn) nret ps) ->
    normal_derivation (nj_branches Γ ci mdecl idecl p 0 idecl.(ind_ctors) brs nbs) ->
    normal_derivation (nj_neutral Γ c nc
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) si) ->
    normal_derivation (nj_neutral Γ (tCase ci p c brs)
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) (normal_instance p.(puinst))
        np nctx nret nbs nc nfNil)
      (case_result_type ci mdecl idecl p indices c) ps)
| dn_neutral_case_irrel Γ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs)
    nl nr np nctx nret nbs nc nI ps T :
    normal_derivation (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
    normal_derivation (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
    normal_form_eqb Σ nl nr = false ->
    normal_derivation (nj_spine Γ (d.(ic_idecl).(ind_type)@[p.(puinst)]) p.(pparams) np T) ->
    normal_derivation (nj_context Γ
      (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) nctx) ->
    normal_derivation (nj_type (Γ ,,, case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)
      p.(preturn) nret ps) ->
    normal_derivation (nj_branches Γ ci d.(ic_mdecl) d.(ic_idecl) p 0
      [d.(ic_cdecl)] [d.(ic_branch)] nbs) ->
    normal_derivation (nj_normal Γ c nc
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ d.(ic_indices))) nI sProp) ->
    normal_derivation (nj_neutral Γ (tCase ci p c brs)
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) (normal_instance p.(puinst))
        np nctx nret nbs nc (nfCons nl (nfCons nr nfNil)))
      (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) c) ps)
| dn_neutral_case_empty Γ ci p c mdecl idecl indices ps np nctx nret nc nI T :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_ctors) = [] ->
    typing Σ Γ (tCase ci p c []) (case_result_type ci mdecl idecl p indices c) ->
    inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
    normal_derivation (nj_spine Γ (idecl.(ind_type)@[p.(puinst)]) p.(pparams) np T) ->
    normal_derivation (nj_context Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
    normal_derivation (nj_type (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
      p.(preturn) nret ps) ->
    normal_derivation (nj_normal Γ c nc
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) nI sProp) ->
    normal_derivation (nj_neutral Γ (tCase ci p c [])
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) (normal_instance p.(puinst))
        np nctx nret nfNil nc nfNil)
      (case_result_type ci mdecl idecl p indices c) ps)
| dn_neutral_fix Γ mfix idx decl args A nds ns s :
    nth_error mfix idx = Some decl -> typing Σ Γ (mkApps (tFix mfix idx) args) A ->
    typing Σ Γ A (tSort s) ->
    normal_derivation (nj_whne Γ (mkApps (tFix mfix idx) args)) ->
    normal_derivation (nj_mfix Γ (fix_context mfix) mfix nds) ->
    normal_derivation (nj_spine Γ decl.(dtype) args ns A) ->
    normal_derivation (nj_neutral Γ (mkApps (tFix mfix idx) args) (nfFix idx nds ns) A s)
| dn_neutral_conv Γ t A B s s' n :
    normal_derivation (nj_neutral Γ t n A s) ->
    typing Σ Γ B (tSort s') -> cumulSpec0 typing Σ Γ Conv A B (tSort s') ->
    normal_derivation (nj_neutral Γ t n B s')

(* The branch's own type is recorded, just as the paper annotates eliminators
   with normal forms of instantiated motives. *)
| dn_context_nil Γ : normal_derivation (nj_context Γ [] nfNil)
| dn_context_assum Γ Δ na A s nΔ nA :
    normal_derivation (nj_context Γ Δ nΔ) ->
    normal_derivation (nj_type (Γ ,,, Δ) A nA s) ->
    normal_derivation (nj_context Γ (vass na A :: Δ)
      (nfCons (nfAssum na.(binder_relevance) nA) nΔ))
| dn_context_def Γ Δ na b A s nΔ nA nb :
    normal_derivation (nj_context Γ Δ nΔ) ->
    normal_derivation (nj_type (Γ ,,, Δ) A nA s) ->
    normal_derivation (nj_normal (Γ ,,, Δ) b nb A nA s) ->
    normal_derivation (nj_context Γ (vdef na b A :: Δ)
      (nfCons (nfDef na.(binder_relevance) nA nb) nΔ))
| dn_branches_nil Γ ci mdecl idecl p k :
    normal_derivation (nj_branches Γ ci mdecl idecl p k [] [] nfNil)
| dn_branches_cons Γ ci mdecl idecl p k cdecl ctors br brs s nctx nty nb nbs :
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
      (case_predicate_term ci mdecl idecl p) k cdecl in
    normal_derivation (nj_context Γ cbty.1 nctx) ->
    normal_derivation (nj_type (Γ ,,, cbty.1) cbty.2 nty s) ->
    normal_derivation (nj_normal (Γ ,,, cbty.1) br.(bbody) nb cbty.2 nty s) ->
    normal_derivation (nj_branches Γ ci mdecl idecl p (S k) ctors brs nbs) ->
    normal_derivation (nj_branches Γ ci mdecl idecl p k (cdecl :: ctors) (br :: brs)
      (nfCons (nfBranch nctx nty nb) nbs))
| dn_mfix_nil Γ Ξ : normal_derivation (nj_mfix Γ Ξ [] nfNil)
| dn_mfix_cons Γ Ξ d ds s nty nty_lift nb nds :
    normal_derivation (nj_type Γ d.(dtype) nty s) ->
    normal_derivation (nj_normal (Γ ,,, Ξ) d.(dbody) nb
      (lift0 #|Ξ| d.(dtype)) nty_lift s) ->
    normal_derivation (nj_mfix Γ Ξ ds nds) ->
    normal_derivation (nj_mfix Γ Ξ (d :: ds)
      (nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg) nty nb) nds)).
End Derivations.

Definition whred1 {cf : checker_flags} Σ Γ t u := @normal_derivation cf Σ (nj_step Γ t u).
Definition whred {cf : checker_flags} Σ Γ t u := @normal_derivation cf Σ (nj_red Γ t u).
Definition whne {cf : checker_flags} Σ Γ t := @normal_derivation cf Σ (nj_whne Γ t).
Definition whnf {cf : checker_flags} Σ Γ t := @normal_derivation cf Σ (nj_whnf Γ t).
Definition deep_type {cf : checker_flags} Σ Γ A nA s :=
  @normal_derivation cf Σ (nj_type Γ A nA s).
Definition deep_type_whnf {cf : checker_flags} Σ Γ A nA s :=
  @normal_derivation cf Σ (nj_type_whnf Γ A nA s).
Definition deep_normal {cf : checker_flags} Σ Γ t n A nA s :=
  @normal_derivation cf Σ (nj_normal Γ t n A nA s).
Definition deep_normal_whnf {cf : checker_flags} Σ Γ t n A nA s :=
  @normal_derivation cf Σ (nj_normal_whnf Γ t n A nA s).

(** The artifact's [Deep.Boundary]: a term derivation determines a derivation
    for exactly the type normal form in its index. This is structural and
    requires neither a normalization instance nor conversion metatheory. *)
Definition normalization_boundary {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_normal Γ _ _ A nA s => deep_type Σ Γ A nA s
  | nj_normal_whnf Γ _ _ A nA s => deep_type_whnf Σ Γ A nA s
  | _ => unit
  end.

Lemma normal_derivation_boundary {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normalization_boundary Σ j.
Proof.
  induction h; cbn [normalization_boundary] in *; try exact tt;
    unfold deep_type, deep_type_whnf in *;
    eauto using dn_type_red, dn_type_sort, dn_type_prod.
Qed.

Lemma deep_normal_boundary {cf : checker_flags} Σ Γ t n A nA s :
  deep_normal Σ Γ t n A nA s -> deep_type Σ Γ A nA s.
Proof. exact (normal_derivation_boundary Σ (nj_normal Γ t n A nA s)). Qed.

Lemma deep_normal_whnf_boundary {cf : checker_flags} Σ Γ t n A nA s :
  deep_normal_whnf Σ Γ t n A nA s -> deep_type_whnf Σ Γ A nA s.
Proof. exact (normal_derivation_boundary Σ (nj_normal_whnf Γ t n A nA s)). Qed.

(** Source sorting is a structural property of type normalization. *)
Definition normalization_type_sorting {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_red_type Γ A _ s | nj_type Γ A _ s | nj_type_whnf Γ A _ s =>
      typing Σ Γ A (tSort s)
  | _ => unit
  end.

Lemma normal_derivation_type_sorting {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normalization_type_sorting Σ j.
Proof. induction h; cbn [normalization_type_sorting] in *; try exact tt; assumption. Qed.

Lemma deep_type_typing {cf : checker_flags} Σ Γ A n s :
  deep_type Σ Γ A n s -> typing Σ Γ A (tSort s).
Proof. exact (normal_derivation_type_sorting Σ (nj_type Γ A n s)). Qed.

(** This is the new normalization assumption, stated independently of
    accessibility of the old reduction. It gives finite deep derivations,
    including the recursive normalization calls needed by irrelevant iota.
    Types and inhabitants have separate operations, as in the artifact's
    normalization judgments. The term operation returns both normal forms.
    Explicit sortings avoid assuming validity of typing at this stage.
    It asserts no soundness/completeness or uniqueness theorem. *)
Class DeepNormalizationIn {cf : checker_flags} (Σ : global_env_ext) := {
  deep_type_normalization_in : forall Γ A s, typing Σ Γ A (tSort s) ->
    { nA : normal_form & deep_type Σ Γ A nA s };
  deep_normalization_in : forall Γ t A s,
    typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
    { nA : normal_form & { n : normal_form & deep_normal Σ Γ t n A nA s } }
}.

Section CaseData.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The declaration and the unique branch are fixed by the case syntax.
    Only the indices, sorting and typing witnesses can vary. *)
Lemma irrelevant_case_shape_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  (ic_mdecl d = ic_mdecl d') * (ic_idecl d = ic_idecl d') *
  (ic_cdecl d = ic_cdecl d') * (ic_branch d = ic_branch d').
Proof.
  pose proof (ic_declared d) as hd. pose proof (ic_declared d') as hd'.
  unshelve eapply declared_inductive_to_gen in hd, hd'; tea.
  destruct (declared_inductive_inj hd hd') as [em ei].
  assert (ec : ic_cdecl d = ic_cdecl d').
  { pose proof (ic_one_constructor d) as h. rewrite -ei (ic_one_constructor d') in h.
    congruence. }
  assert (eb : ic_branch d = ic_branch d').
  { pose proof (ic_one_branch d) as h. pose proof (ic_one_branch d') as h'. congruence. }
  exact (((eq_sym em, eq_sym ei), ec), eb).
Qed.

Lemma irrelevant_case_context_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) : ic_context d = ic_context d'.
Proof.
  destruct (irrelevant_case_shape_unique d d') as [[[em ei] ec] eb].
  unfold ic_context. now rewrite em ei ec eb.
Qed.

Lemma irrelevant_case_right_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) : ic_right d = ic_right d'.
Proof.
  destruct (irrelevant_case_shape_unique d d') as [[[em ei] ec] eb].
  unfold ic_right. now rewrite em ei ec eb.
Qed.

Lemma irrelevant_case_left_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  ic_indices d = ic_indices d' -> ic_left d = ic_left d'.
Proof.
  intro es. destruct (irrelevant_case_shape_unique d d') as [[[em ei] ec] eb].
  unfold ic_left. now rewrite em ei ec eb es.
Qed.

(** The reduct also ignores the indices and sorting witnesses. *)
Lemma irrelevant_case_reduct_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) : ic_reduct d = ic_reduct d'.
Proof.
  destruct (irrelevant_case_shape_unique d d') as [[[em ei] ec] eb].
  unfold ic_reduct. now rewrite em ei ec eb.
Qed.
End CaseData.

(** Moving an irrelevant singleton match to a context below it.  Every field
    of [irrelevant_case_data] is a typing or a [wf_local] judgement, so each
    moves by [context_cumulativity_typing]; the two comparison types live
    under the branch context, which [context_cumulativity_wf_local] extends
    the relation to.  The declarations, the branch and the indices are
    unchanged, so the reduct is unchanged too. *)
Section CaseDataContext.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Definition irrelevant_case_data_ctx {Γ Δ ci p c brs}
    (hc : cumul_ctx Σ Δ Γ) (hw : wf_local Σ Δ)
    (d : irrelevant_case_data Σ Γ ci p c brs)
    : irrelevant_case_data Σ Δ ci p c brs :=
  {| ic_mdecl := d.(ic_mdecl); ic_idecl := d.(ic_idecl);
     ic_cdecl := d.(ic_cdecl); ic_indices := d.(ic_indices);
     ic_branch := d.(ic_branch); ic_sort := d.(ic_sort);
     ic_declared := d.(ic_declared);
     ic_relevance := d.(ic_relevance);
     ic_elimination := d.(ic_elimination);
     ic_scrutinee := context_cumulativity_typing hc hw d.(ic_scrutinee);
     ic_irrelevant :=
       (d.(ic_irrelevant).π1;
        (context_cumulativity_typing hc hw (fst d.(ic_irrelevant).π2),
         snd d.(ic_irrelevant).π2));
     ic_one_constructor := d.(ic_one_constructor);
     ic_one_branch := d.(ic_one_branch);
     ic_case_typing := context_cumulativity_typing hc hw d.(ic_case_typing);
     ic_context_wf := fst (context_cumulativity_wf_local hc hw d.(ic_context_wf));
     ic_left_typing := context_cumulativity_typing
       (snd (context_cumulativity_wf_local hc hw d.(ic_context_wf)))
       (fst (context_cumulativity_wf_local hc hw d.(ic_context_wf)))
       d.(ic_left_typing);
     ic_right_typing := context_cumulativity_typing
       (snd (context_cumulativity_wf_local hc hw d.(ic_context_wf)))
       (fst (context_cumulativity_wf_local hc hw d.(ic_context_wf)))
       d.(ic_right_typing) |}.

(** The projections the reduction rules read off the data are unchanged by
    the move: none of them mentions the ambient context except through the
    branch context, which is the same list on both sides.  Each holds by
    computation, which is why the transport above is a record literal rather
    than a tactic proof. *)
Section CaseDataCtxShape.
Context {Γ Δ ci p c brs} (hc : cumul_ctx Σ Δ Γ) (hw : wf_local Σ Δ)
  (d : irrelevant_case_data Σ Γ ci p c brs).
Let d' := irrelevant_case_data_ctx hc hw d.

Lemma ic_ctx_sort : ic_sort d' = ic_sort d.
Proof using Type. reflexivity. Qed.
Lemma ic_ctx_left : ic_left d' = ic_left d.
Proof using Type. reflexivity. Qed.
Lemma ic_ctx_right : ic_right d' = ic_right d.
Proof using Type. reflexivity. Qed.
Lemma ic_ctx_reduct : ic_reduct d' = ic_reduct d.
Proof using Type. reflexivity. Qed.
End CaseDataCtxShape.

End CaseDataContext.

(* ========================================================================== *)
(** * Contexts that store the same bodies                                     *)
(*                                                                            *)
(*  Weak head reduction is context sensitive in exactly one place, [dn_rel],   *)
(*  which unfolds the body stored at a variable, and [dn_whne_rel] is blocked  *)
(*  in exactly one place, when there is no such body.  So the condition a      *)
(*  context change has to satisfy is that it store the SAME BODIES; the types  *)
(*  may move, which is what the conversion clients need.                       *)
(* ========================================================================== *)

Definition ctx_bodies_eq (Δ Γ : context) : Prop :=
  forall i, option_map decl_body (nth_error Δ i)
            = option_map decl_body (nth_error Γ i).

Lemma ctx_bodies_eq_refl {Γ} : ctx_bodies_eq Γ Γ.
Proof. intro i; reflexivity. Qed.

Lemma ctx_bodies_eq_snoc {Δ Γ d d'} :
  ctx_bodies_eq Δ Γ -> decl_body d = decl_body d' ->
  ctx_bodies_eq (Δ ,, d) (Γ ,, d').
Proof.
  intros h e [|i]; cbn; [now rewrite e|exact (h i)].
Qed.

Lemma ctx_bodies_eq_app {Δ Γ Ξ} :
  ctx_bodies_eq Δ Γ -> ctx_bodies_eq (Δ ,,, Ξ) (Γ ,,, Ξ).
Proof.
  intro h. induction Ξ as [|d Ξ ih]; [exact h|].
  now apply ctx_bodies_eq_snoc.
Qed.


(* ========================================================================== *)
(** * Moving a normalization derivation to a context below it                 *)
(*                                                                            *)
(*  Every judgment carries its ambient context first, so one projection and    *)
(*  one substitution suffice to state the move uniformly over all fifteen.     *)
(* ========================================================================== *)

Definition nj_ctx (j : normalization_judgment) : context :=
  match j with
  | nj_step Γ _ _ | nj_red Γ _ _ | nj_red_type Γ _ _ _ | nj_red_term Γ _ _ _ _
  | nj_whne Γ _ | nj_whnf Γ _ | nj_type Γ _ _ _ | nj_type_whnf Γ _ _ _
  | nj_normal Γ _ _ _ _ _ | nj_normal_whnf Γ _ _ _ _ _ | nj_neutral Γ _ _ _ _
  | nj_spine Γ _ _ _ _ | nj_context Γ _ _ | nj_branches Γ _ _ _ _ _ _ _ _
  | nj_mfix Γ _ _ _ => Γ
  end.

Definition nj_move (Δ : context) (j : normalization_judgment)
    : normalization_judgment :=
  match j with
  | nj_step _ t u => nj_step Δ t u
  | nj_red _ t u => nj_red Δ t u
  | nj_red_type _ A A' s => nj_red_type Δ A A' s
  | nj_red_term _ t t' A s => nj_red_term Δ t t' A s
  | nj_whne _ t => nj_whne Δ t
  | nj_whnf _ t => nj_whnf Δ t
  | nj_type _ A nA s => nj_type Δ A nA s
  | nj_type_whnf _ A nA s => nj_type_whnf Δ A nA s
  | nj_normal _ t n A nA s => nj_normal Δ t n A nA s
  | nj_normal_whnf _ t n A nA s => nj_normal_whnf Δ t n A nA s
  | nj_neutral _ t n A s => nj_neutral Δ t n A s
  | nj_spine _ T args n T' => nj_spine Δ T args n T'
  | nj_context _ Ξ n => nj_context Δ Ξ n
  | nj_branches _ ci mdecl idecl p k ctors brs n =>
      nj_branches Δ ci mdecl idecl p k ctors brs n
  | nj_mfix _ Ξ defs n => nj_mfix Δ Ξ defs n
  end.

Section NormalContextChange.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The context change a normalization derivation admits: the DECORATED
    relation, because every rule carries typing premises and
    [context_cumulativity_typing] consumes nothing weaker; a [wf_local] for
    the target, for the same reason; and equality of the stored BODIES,
    because [dn_rel] unfolds the body at a variable and [dn_whne_rel] is
    blocked exactly when there is none.  This is the same triple the legacy
    weak-head development asks for, and for the same three reasons. *)
Lemma normal_derivation_ctx {j} (h : normal_derivation Σ j) :
  forall Δ, cumul_ctx Σ Δ (nj_ctx j) -> wf_local Σ Δ -> ctx_bodies_eq Δ (nj_ctx j) ->
  normal_derivation Σ (nj_move Δ j).
Proof.
  induction h; intros D hc hw hb; cbn [nj_ctx nj_move] in *.
  (* Every rule whose premises stay in the ambient context and carry no
     typing, no conversion and no variable lookup. *)
  all: try solve [econstructor; eauto].
  (* The two rules that read the BODY stored at a variable. *)
  all: try solve [ first [apply dn_rel | apply dn_whne_rel];
         match goal with |- option_map decl_body (nth_error _ ?i) = _ =>
           now rewrite (hb i) end ].
  (* Typing premises and conversion decorations move by
     [context_cumulativity_typing] and [context_cumulativity_cumulSpec0]. *)
  all: try solve [
    repeat match goal with H : typing Σ ?G _ _ |- _ =>
      apply (context_cumulativity_typing hc hw) in H end;
    repeat match goal with H : cumulSpec0 typing Σ ?G _ _ _ _ |- _ =>
      apply (context_cumulativity_cumulSpec0 hc hw) in H end;
    econstructor; eauto ].
  (* The rules with a premise under an extension [Γ ,,, Ξ] need the relation
     and the body equality extended to it, which is what
     [context_cumulativity_wf_local] and [ctx_bodies_eq_app] give; the
     [wf_local Σ (Γ ,,, Ξ)] they consume is read off the premise's own
     sorting. *)
  all: assert (ext : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
         (wf_local Σ (D ,,, Ξ) × cumul_ctx Σ (D ,,, Ξ) (Γ ,,, Ξ))
         × ctx_bodies_eq (D ,,, Ξ) (Γ ,,, Ξ))
       by (intros Ξ0 wΞ; split;
           [exact (context_cumulativity_wf_local hc hw wΞ)
           |now apply ctx_bodies_eq_app]).
  all: try solve [
    match goal with
    | hs : normal_derivation Σ (nj_type (?G ,,, ?X) _ _ _) |- _ =>
        destruct (ext X (typing_wf_local (normal_derivation_type_sorting Σ _ hs)))
          as [[w' c'] b']
    | hs : normal_derivation Σ (nj_type (?dd :: ?G) _ _ _) |- _ =>
        destruct (ext [dd] (typing_wf_local (normal_derivation_type_sorting Σ _ hs)))
          as [[w' c'] b']
    | hs : normal_derivation Σ (nj_normal (?G ,,, ?X) _ _ _ _ _) |- _ =>
        destruct (ext X (typing_wf_local (normal_derivation_type_sorting Σ _
                    (normal_derivation_boundary Σ _ hs)))) as [[w' c'] b']
    end;
    repeat match goal with H : typing Σ ?G _ _ |- _ =>
      apply (context_cumulativity_typing hc hw) in H end;
    econstructor; eauto ].

  (* --- the eight rules the passes above do not reach ------------------- *)

  (* dn_iota_irrel: the case data moves by [irrelevant_case_data_ctx], and
     its projections are unchanged by the move, so the two guard derivations
     move by the extension at the branch context. *)
  - destruct (ext (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                     d.(ic_branch) d.(ic_cdecl)).1 d.(ic_context_wf))
      as [[w' c'] b'].
    exact (dn_iota_irrel Σ D ci p c brs (irrelevant_case_data_ctx hc hw d) nl nr
             (IHh1 _ c' w' b') (IHh2 _ c' w' b') e).

  (* dn_fix: the relevance of the structural argument's type. *)
  - destruct i as [s0 [hs hr]].
    exact (dn_fix Σ D mfix idx args a narg fn Targ e e0 e1 e2
             (context_cumulativity_typing hc hw t)
             (s0; (context_cumulativity_typing hc hw hs, hr))).

  (* dn_whne_case_irrel: as dn_iota_irrel. *)
  - destruct (ext (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                     d.(ic_branch) d.(ic_cdecl)).1 d.(ic_context_wf))
      as [[w' c'] b'].
    exact (dn_whne_case_irrel Σ D ci p c brs (irrelevant_case_data_ctx hc hw d)
             nl nr (IHh1 _ c' w' b') (IHh2 _ c' w' b') e).

  (* dn_type_prod, dn_normal_prod, dn_normal_fun, dn_neutral_app: one
     extension by a [vass], the domain's own sorting supplying its
     well formedness. *)
  - destruct (ext [vass na A] (typing_wf_local (normal_derivation_type_sorting Σ _ h2)))
      as [[w' c'] b'].
    exact (dn_type_prod Σ D na A B s1 s2 S nA nB
             (context_cumulativity_typing hc hw t)
             (IHh1 D hc hw hb) (IHh2 (D ,, vass na A) c' w' b')).
  - destruct (ext [vass na A] (typing_wf_local (normal_derivation_type_sorting Σ _ h2)))
      as [[w' c'] b'].
    exact (dn_normal_prod Σ D na A B s1 s2 S U nA nB
             (context_cumulativity_typing hc hw t)
             (context_cumulativity_typing hc hw t0)
             (IHh1 D hc hw hb) (IHh2 (D ,, vass na A) c' w' b')).
  - destruct (ext [vass na A] (typing_wf_local (normal_derivation_type_sorting Σ _ h2)))
      as [[w' c'] b'].
    exact (dn_normal_fun Σ D na f A B s1 s2 S nA nB nf
             (context_cumulativity_typing hc hw t)
             (context_cumulativity_typing hc hw t0)
             (IHh1 D hc hw hb) (IHh2 (D ,, vass na A) c' w' b')
             (IHh3 (D ,, vass na A) c' w' b')).
  - destruct (ext [vass na A] (typing_wf_local (normal_derivation_type_sorting Σ _ h4)))
      as [[w' c'] b'].
    exact (dn_neutral_app Σ D f a na A B s1 s2 S nf nA nB na'
             (IHh1 D hc hw hb) e (IHh2 D hc hw hb) (IHh3 D hc hw hb)
             (IHh4 (D ,, vass na A) c' w' b') (IHh5 D hc hw hb)).

  (* dn_neutral_case_irrel: two extensions, the branch context for the guard
     and the predicate context for the return type. *)
  - destruct (ext (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                     d.(ic_branch) d.(ic_cdecl)).1 d.(ic_context_wf))
      as [[w1 c1] b1].
    destruct (ext (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)
                  (typing_wf_local (normal_derivation_type_sorting Σ _ h5)))
      as [[w2 c2] b2].
    exact (dn_neutral_case_irrel Σ D ci p c brs (irrelevant_case_data_ctx hc hw d)
             nl nr np nctx nret nbs nc nI ps T
             (IHh1 _ c1 w1 b1) (IHh2 _ c1 w1 b1) e
             (IHh3 D hc hw hb) (IHh4 D hc hw hb) (IHh5 _ c2 w2 b2)
             (IHh6 D hc hw hb) (IHh7 D hc hw hb)).
Qed.

(** The instance the clients use.  This used to be the open statement
    [DeepTypeContextChange]; it is a theorem now. *)
Theorem deep_type_ctx {Γ Δ A nA s} :
  cumul_ctx Σ Δ Γ -> wf_local Σ Δ -> ctx_bodies_eq Δ Γ ->
  deep_type Σ Γ A nA s -> deep_type Σ Δ A nA s.
Proof.
  intros hc hw hb h. exact (normal_derivation_ctx h Δ hc hw hb).
Qed.
End NormalContextChange.

(** The two open bridges between deep type normalization and declarative
    conversion. They concern only the type comparison used by irrelevant
    iota, not hybrid algorithmic conversion. Neither is postulated globally.
    Existence of normalization witnesses alone does not establish them. *)
Definition DeepTypeComparisonSound {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A B nA nB s,
    deep_type Σ Γ A nA s -> deep_type Σ Γ B nB s ->
    normal_form_eqb Σ nA nB = true ->
    cumulSpec0 typing Σ Γ Conv A B (tSort s).

Definition DeepTypeComparisonComplete {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A B nA nB s,
    deep_type Σ Γ A nA s -> deep_type Σ Γ B nB s ->
    cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
    normal_form_eqb Σ nA nB = true.

(** [DeepTypeComparisonComplete] restricted to WEAK HEAD NORMAL types.  The
    reduction phase of [deep_type] is free for this direction: [dn_red_type]
    carries the conversion between a type and its weak head reduct as a
    decoration, so the two reducts are convertible whenever the two sources
    are, and neither reduction sequence has to be inspected.  In particular
    the irrelevant iota steps inside those sequences are never looked at,
    which is what would otherwise make the statement circular: firing
    [dn_iota_irrel] needs the deep test to ACCEPT, while [cumul_iota_irrel]
    only supplies the declarative guard. *)
Definition DeepTypeComparisonCompleteWhnf {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
  forall Γ A B nA nB s,
    deep_type_whnf Σ Γ A nA s -> deep_type_whnf Σ Γ B nB s ->
    whnf Σ Γ A -> whnf Σ Γ B ->
    cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
    normal_form_eqb Σ nA nB = true.

Theorem deep_type_comparison_complete_of_whnf {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ} :
  DeepTypeComparisonCompleteWhnf Σ -> DeepTypeComparisonComplete Σ.
Proof.
  intros hw Γ A B nA nB s hA hB hconv.
  unfold deep_type in hA, hB.
  depelim hA. depelim hB.
  rename A' into A2, A'0 into B2.
  (* the two reduction phases, with their conversion decorations *)
  depelim hA1. depelim hB1.
  eapply hw; [exact hA2|exact hB2|assumption|assumption|].
  (* A2 = A = B = B2 *)
  eapply cumul_Trans; [exact (typing_closed_context t)| |].
  - exact (cumul_Sym typing Σ Γ Conv A A2 (tSort s) c).
  - eapply cumul_Trans; [exact (typing_closed_context t)|exact hconv|exact c0].
Qed.

(** The local obligation at an irrelevant singleton match: changing its
    typing data and normalization witnesses must not change the boolean
    decision. In particular the sorting universes and scrutinee indices may
    differ. This is an explicit premise, not an axiom or normalization field.
    The former cumulativity counterexample is excluded by conversion-only
    typing and universe equality. [PCUICNormalCaseConversionTests] checks the
    corresponding successful case. The fixpoint/application overlap is also
    excluded: [dn_neutral_app] rejects fixpoint heads, and
    [PCUICNormalFixTests] checks the retained spine normalization and case
    reduction. General consistency remains to be proved. *)
Definition IrrelevantCaseTestConsistent {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ci p c brs (d d' : irrelevant_case_data Σ Γ ci p c brs) nl nr nl' nr',
    deep_type Σ (ic_context d) (ic_left d) nl (ic_sort d) ->
    deep_type Σ (ic_context d) (ic_right d) nr (ic_sort d) ->
    deep_type Σ (ic_context d') (ic_left d') nl' (ic_sort d') ->
    deep_type Σ (ic_context d') (ic_right d') nr' (ic_sort d') ->
    normal_form_eqb Σ nl nr = normal_form_eqb Σ nl' nr'.

Section MatchDecision.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}
  {ci : case_info} {p : predicate term} {c : term} {brs : list (branch term)}.
Context (d : irrelevant_case_data Σ Γ ci p c brs).

(** The result records which outcome the finite comparison selected. The
    stuck side is neutral even if the proof is not neutral; the reducing side
    can fire even on a variable. Neither asks for a reduction of [c]. *)
Inductive irrelevant_case_outcome (nl nr : normal_form) : Type :=
| case_reduces : normal_form_eqb Σ nl nr = true ->
    whred1 Σ Γ (tCase ci p c brs) (ic_reduct d) -> irrelevant_case_outcome nl nr
| case_stuck : normal_form_eqb Σ nl nr = false ->
    whne Σ Γ (tCase ci p c brs) -> irrelevant_case_outcome nl nr.

Definition decide_irrelevant_case {nl nr}
    (hl : deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort))
    : irrelevant_case_outcome nl nr.
Proof.
  destruct (normal_form_eqb Σ nl nr) eqn:e.
  - apply case_reduces; [exact e|]. exact (dn_iota_irrel Σ Γ ci p c brs d nl nr hl hr e).
  - apply case_stuck; [exact e|]. exact (dn_whne_case_irrel Σ Γ ci p c brs d nl nr hl hr e).
Defined.

(** With the normalization assumption, the call sites supply just the typed
    case data. This function does not assume decidability of conversion. The
    later equi-normalization theorem will identify its boolean test with the
    declarative conversion premise of [cumul_iota_irrel]. *)
Definition normalize_irrelevant_case {norm : DeepNormalizationIn Σ} :
    { nl : normal_form & { nr : normal_form & irrelevant_case_outcome nl nr } }.
Proof.
  destruct (deep_type_normalization_in (ic_context d) (ic_left d) d.(ic_sort)
    d.(ic_left_typing)) as [nl hl].
  destruct (deep_type_normalization_in (ic_context d) (ic_right d) d.(ic_sort)
    d.(ic_right_typing)) as [nr hr].
  exists nl, nr. exact (decide_irrelevant_case hl hr).
Defined.

Lemma irrelevant_case_equal {n}
    (hl : deep_type Σ (ic_context d) (ic_left d) n d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) n d.(ic_sort)) :
    whred1 Σ Γ (tCase ci p c brs) (ic_reduct d).
Proof. exact (dn_iota_irrel Σ Γ ci p c brs d n n hl hr (normal_form_eqb_refl Σ n)). Qed.

Lemma irrelevant_case_different {nl nr}
    (hl : deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort))
    (hne : normal_form_eqb Σ nl nr = false) :
    whnf Σ Γ (tCase ci p c brs).
Proof. exact (dn_whnf_ne Σ Γ _ (dn_whne_case_irrel Σ Γ ci p c brs d nl nr hl hr hne)). Qed.
End MatchDecision.
