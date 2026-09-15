(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping PCUICEquality.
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
    previous metatheory is explicitly over PCUICNormalLegacy. General deep
    soundness/completeness, determinism and injective-renaming stability
    remain open. Disequality of deep forms is NOT preserved by an arbitrary
    variable-identifying renaming. *)

Local Open Scope type_scope.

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
    [case_comparison_left] lives under the BRANCH context, as in cumul_iota_irrel. *)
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
    is_relevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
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
    is_relevant typing Σ Γ T -> unfold_cofix mfix idx = Some (narg, fn) ->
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
    isConstruct_app a = true -> typing Σ Γ a Targ -> is_relevant typing Σ Γ Targ ->
    normal_derivation (nj_step Γ (tApp (mkApps (tFix mfix idx) args) a)
      (mkApps fn (args ++ [a])))
| dn_fix_arg Γ mfix idx args a a' narg fn Targ :
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
    typing Σ Γ a Targ -> is_relevant typing Σ Γ Targ ->
    normal_derivation (nj_step Γ a a') ->
    normal_derivation (nj_step Γ (tApp (mkApps (tFix mfix idx) args) a)
      (tApp (mkApps (tFix mfix idx) args) a'))
| dn_app Γ f f' a : normal_derivation (nj_step Γ f f') ->
    normal_derivation (nj_step Γ (tApp f a) (tApp f' a))
| dn_case Γ ci p c c' brs T :
    typing Σ Γ c T -> is_relevant typing Σ Γ T ->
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
| dn_whne_fix_irrel Γ mfix idx args narg fn a Targ :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
    typing Σ Γ a Targ -> is_irrelevant typing Σ Γ Targ ->
    normal_derivation (nj_whne Γ (mkApps (tFix mfix idx) args))
| dn_whne_case Γ ci p c brs T :
    typing Σ Γ c T -> is_relevant typing Σ Γ T ->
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
    is_irrelevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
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
    is_relevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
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
    is_irrelevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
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
