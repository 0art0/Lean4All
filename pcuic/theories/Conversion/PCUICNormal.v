(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping PCUICEquality PCUICGlobalEnv
  PCUICOnFreeVars PCUICClosedTyp PCUICContextConversionTyp.
From MetaRocq.PCUIC Require Export PCUICNormalForms.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

(** Mutual weak-head reduction and deep normalization. An irrelevant singleton
   case reduces when its return and branch types have equal deep forms, and
   is neutral otherwise; neither rule normalizes the proof scrutinee. Type
   and term normalization are distinct judgments. [PCUICAlgoConvHybrid] uses
   this presentation for conversion. Longer notes:
   [proof-commentary.md#pcuicnormal]. *)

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
    (tSort ic_sort);
  (** The indices are the ones the match carries in its syntax, so the types
      the test compares are determined by the term. *)
  ic_pindices : p.(pindices) = ic_indices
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
Arguments ic_pindices {cf Σ Γ ci p c brs} _.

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
  let arguments := List.rev (make_projections ci_br c p.(pparams) p.(pindices) p.(puinst)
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
| dn_iota Γ ci k u args p brs br indices T :
    typing Σ Γ (mkApps (tConstruct ci.(ci_ind) k u) args)
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    (* The match itself is typed, as in [cumul_iota_rel]; the branch context is
       otherwise unconstrained, and renaming commutes with [iota_red] only on
       the branch contexts typing produces. *)
    typing Σ Γ (tCase ci p (mkApps (tConstruct ci.(ci_ind) k u) args) brs) T ->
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
    normal_sort_eqb Σ S (Sort.super s) = true ->
    normal_derivation (nj_type_whnf Γ (tSort s) (nfSort s) S)
| dn_type_prod Γ na A B s1 s2 S nA nB :
    typing Σ Γ (tProd na A B) (tSort S) ->
    (* The sort is the one the domain and codomain sorts compute, modulo the
       ambient constraints, so that it is determined by the derivation. *)
    normal_sort_eqb Σ S (Sort.sort_of_product s1 s2) = true ->
    normal_derivation (nj_type Γ A nA s1) ->
    normal_derivation (nj_type (Γ ,, vass na A) B nB s2) ->
    normal_derivation (nj_type_whnf Γ (tProd na A B)
      (nfProd na.(binder_relevance) nA nB) S)
| dn_type_ind Γ i u args mdecl idecl s S ns :
    declared_inductive Σ i mdecl idecl ->
    typing Σ Γ (mkApps (tInd i u) args) (tSort S) ->
    normal_sort_eqb Σ S s = true ->
    normal_derivation (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s)) ->
    normal_derivation (nj_type_whnf Γ (mkApps (tInd i u) args)
      (nfInd i (normal_instance u) ns) S)
| dn_type_neutral Γ A nA s s' S :
    typing Σ Γ A (tSort s) -> normal_derivation (nj_whne Γ A) ->
    (* The inferred type of the neutral is a sort, compared with the expected
       one modulo the ambient constraints. The sort index of the neutral
       judgment is free, so that a normalization of the neutral as a TERM at
       a sort is also a normalization of it as a TYPE. *)
    normal_derivation (nj_neutral Γ A nA (tSort s') S) ->
    normal_sort_eqb Σ s s' = true ->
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
    typing Σ Γ (tSort s) (tSort S) ->
    normal_derivation (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
    normal_sort_eqb Σ S (Sort.super s) = true ->
    normal_derivation (nj_normal_whnf Γ (tSort s) (nfSort s)
      (tSort S) (nfSort S) U)
| dn_normal_prod Γ na A B s1 s2 S U nA nB :
    typing Σ Γ (tProd na A B) (tSort S) ->
    normal_derivation (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
    normal_sort_eqb Σ S (Sort.sort_of_product s1 s2) = true ->
    normal_derivation (nj_type Γ A nA s1) ->
    normal_derivation (nj_type (Γ ,, vass na A) B nB s2) ->
    normal_derivation (nj_normal_whnf Γ (tProd na A B)
      (nfProd na.(binder_relevance) nA nB) (tSort S) (nfSort S) U)
| dn_normal_fun Γ na f A B s1 s2 S nA nB nf :
    typing Σ Γ f (tProd na A B) ->
    typing Σ Γ (tProd na A B) (tSort S) ->
    normal_sort_eqb Σ S (Sort.sort_of_product s1 s2) = true ->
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
    normal_derivation (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
    normal_sort_eqb Σ S s = true ->
    normal_derivation (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s)) ->
    normal_derivation (nj_normal_whnf Γ (mkApps (tInd i u) args)
      (nfInd i (normal_instance u) ns) (tSort S) (nfSort S) U)
(* Constructor and cofixpoint applications have their type INFERRED from
   the spine; its normal form is compared with the expected type's. *)
| dn_normal_construct Γ i k u args mdecl idecl cdecl v params T ns nI s nT sT :
    declared_constructor Σ (i,k) mdecl idecl cdecl -> idecl.(ind_projs) = [] ->
    typing Σ Γ (mkApps (tConstruct i k u) args) (mkApps (tInd i v) params) ->
    normal_derivation (nj_type_whnf Γ (mkApps (tInd i v) params) nI s) ->
    normal_derivation (nj_spine Γ (type_of_constructor mdecl cdecl (i,k) u) args ns T) ->
    normal_derivation (nj_type Γ T nT sT) ->
    normal_form_eqb Σ nI nT = true ->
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
| dn_normal_cofix Γ mfix idx decl args i u params mdecl idecl nds ns T nI s nT sT :
    nth_error mfix idx = Some decl -> declared_inductive Σ i mdecl idecl ->
    idecl.(ind_projs) = [] ->
    typing Σ Γ (mkApps (tCoFix mfix idx) args) (mkApps (tInd i u) params) ->
    normal_derivation (nj_type_whnf Γ (mkApps (tInd i u) params) nI s) ->
    normal_derivation (nj_mfix Γ (fix_context mfix) mfix nds) ->
    normal_derivation (nj_spine Γ decl.(dtype) args ns T) ->
    normal_derivation (nj_type Γ T nT sT) ->
    normal_form_eqb Σ nI nT = true ->
    normal_derivation (nj_normal_whnf Γ (mkApps (tCoFix mfix idx) args)
      (nfCoFix idx nds ns) (mkApps (tInd i u) params) nI s)
(* A neutral term normalizes at the type inferred for it; the expected
   type's normal form and the inferred type's are compared, as in the
   artifact's neutral rule. *)
| dn_normal_neutral Γ t A n nA s A' nA' s' :
    typing Σ Γ t A ->
    normal_derivation (nj_type_whnf Γ A nA s) ->
    (match A with tProd _ _ _ => False | _ => True end) ->
    (forall i u args mdecl idecl, A = mkApps (tInd i u) args ->
      declared_inductive Σ i mdecl idecl -> idecl.(ind_projs) = []) ->
    normal_derivation (nj_neutral Γ t n A' s') ->
    normal_derivation (nj_type Γ A' nA' s') ->
    normal_form_eqb Σ nA nA' = true ->
    normal_derivation (nj_normal_whnf Γ t n A nA s)

(* Normalizing spines follows the declared telescope, including let entries. *)
| dn_spine_nil Γ T : normal_derivation (nj_spine Γ T [] nfNil T)
(* The argument records the normal forms of the binder's domain and
   codomain, as the artifact's spines do. *)
| dn_spine_cons Γ na A B a args n ns T nA nB s s2 :
    normal_derivation (nj_normal Γ a n A nA s) ->
    normal_derivation (nj_type (Γ ,, vass na A) B nB s2) ->
    normal_derivation (nj_spine Γ (B {0 := a}) args ns T) ->
    normal_derivation (nj_spine Γ (tProd na A B) (a :: args)
      (nfCons (nfArg na.(binder_relevance) nA nB n) ns) T)
| dn_spine_let Γ na b B T args ns T' :
    normal_derivation (nj_spine Γ (T {0 := b}) args ns T') ->
    normal_derivation (nj_spine Γ (tLetIn na b B T) args ns T')
| dn_spine_step Γ T U s args ns T' :
    typing Σ Γ T (tSort s) ->
    normal_derivation (nj_step Γ T U) ->
    cumulSpec0 typing Σ Γ Conv T U (tSort s) ->
    normal_derivation (nj_spine Γ U args ns T') ->
    normal_derivation (nj_spine Γ T args ns T')

(* Deep neutrals retain the types of dependent subterms. The type of a
   neutral is INFERRED: the declared type of a variable or constant, the
   substituted codomain of an application, the computed type of a projection,
   match or fixpoint application, and weak head reducts of these
   ([dn_neutral_red]). No rule retypes a neutral along a conversion, so the
   type is determined by the term up to weak head reduction. *)
| dn_neutral_rel Γ i decl s :
    nth_error Γ i = Some decl -> normal_derivation (nj_whne Γ (tRel i)) ->
    typing Σ Γ (lift0 (S i) decl.(decl_type)) (tSort s) ->
    normal_derivation (nj_neutral Γ (tRel i) (nfRel i) (lift0 (S i) decl.(decl_type)) s)
| dn_neutral_const Γ c u decl s :
    declared_constant Σ c decl ->
    typing Σ Γ (tConst c u) decl.(cst_type)@[u] -> normal_derivation (nj_whne Γ (tConst c u)) ->
    typing Σ Γ decl.(cst_type)@[u] (tSort s) ->
    normal_derivation (nj_neutral Γ (tConst c u) (nfConst c (normal_instance u))
      decl.(cst_type)@[u] s)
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
(* The type of a match is computed from its syntax, indices included. The
   scrutinee is a neutral at its inferred type [Tc], whose normal form is
   compared with that of the type the syntax assigns it, as in
   [dn_normal_neutral]. *)
| dn_neutral_case Γ ci p c brs mdecl idecl ps si sE np nctx nret nbs nc nE Tc nTc T :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    typing Σ Γ (tCase ci p c brs) (case_result_type ci mdecl idecl p p.(pindices) c) ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    normal_derivation (nj_whne Γ (tCase ci p c brs)) ->
    normal_derivation (nj_spine Γ (idecl.(ind_type)@[p.(puinst)]) p.(pparams) np T) ->
    normal_derivation (nj_context Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
    normal_derivation (nj_type (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
      p.(preturn) nret ps) ->
    normal_derivation (nj_branches Γ ci mdecl idecl p 0 idecl.(ind_ctors) brs nbs) ->
    normal_derivation (nj_type_whnf Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ p.(pindices))) nE sE) ->
    normal_derivation (nj_neutral Γ c nc Tc si) ->
    normal_derivation (nj_type Γ Tc nTc si) ->
    normal_form_eqb Σ nE nTc = true ->
    normal_derivation (nj_neutral Γ (tCase ci p c brs)
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) (normal_instance p.(puinst))
        np nctx nret nbs nc nfNil)
      (case_result_type ci mdecl idecl p p.(pindices) c) ps)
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
| dn_neutral_case_empty Γ ci p c mdecl idecl ps np nctx nret nc nI T :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_ctors) = [] ->
    typing Σ Γ (tCase ci p c []) (case_result_type ci mdecl idecl p p.(pindices) c) ->
    inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
    normal_derivation (nj_spine Γ (idecl.(ind_type)@[p.(puinst)]) p.(pparams) np T) ->
    normal_derivation (nj_context Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
    normal_derivation (nj_type (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
      p.(preturn) nret ps) ->
    normal_derivation (nj_normal Γ c nc
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ p.(pindices))) nI sProp) ->
    normal_derivation (nj_neutral Γ (tCase ci p c [])
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) (normal_instance p.(puinst))
        np nctx nret nfNil nc nfNil)
      (case_result_type ci mdecl idecl p p.(pindices) c) ps)
| dn_neutral_fix Γ mfix idx decl args A nds ns s :
    nth_error mfix idx = Some decl -> typing Σ Γ (mkApps (tFix mfix idx) args) A ->
    typing Σ Γ A (tSort s) ->
    normal_derivation (nj_whne Γ (mkApps (tFix mfix idx) args)) ->
    normal_derivation (nj_mfix Γ (fix_context mfix) mfix nds) ->
    normal_derivation (nj_spine Γ decl.(dtype) args ns A) ->
    normal_derivation (nj_neutral Γ (mkApps (tFix mfix idx) args) (nfFix idx nds ns) A s)
| dn_neutral_red Γ t A A' s n :
    normal_derivation (nj_neutral Γ t n A s) ->
    normal_derivation (nj_red_type Γ A A' s) ->
    typing Σ Γ A' (tSort s) ->
    normal_derivation (nj_neutral Γ t n A' s)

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

    The last field is the BINARY form, the artifact's [DeclToDn]
    (DecideConv/theories/Corollaries.v): two convertible terms normalize,
    at their common type and with one normal form for that type, to normal
    forms the comparator identifies.  The artifact obtains it from its
    logical relation; here it is part of the assumption, and it is what the
    inversion properties of the specification are read off. *)
Class DeepNormalizationIn {cf : checker_flags} (Σ : global_env_ext) := {
  deep_type_normalization_in : forall Γ A s, typing Σ Γ A (tSort s) ->
    { nA : normal_form & deep_type Σ Γ A nA s };
  deep_normalization_in : forall Γ t A s,
    typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
    { nA : normal_form & { n : normal_form & deep_normal Σ Γ t n A nA s } };
  deep_conv_normalization_in : forall Γ t u A s,
    cumulSpec0 typing Σ Γ Conv t u A -> typing Σ Γ A (tSort s) ->
    { nA : normal_form & { n : normal_form & { m : normal_form &
      deep_normal Σ Γ t n A nA s × deep_normal Σ Γ u m A nA s ×
      (normal_form_eqb Σ n m = true) } } }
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
       d.(ic_right_typing);
     ic_pindices := d.(ic_pindices) |}.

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

(** The test of an irrelevant match moves along a conversion of the context:
    the two compared types normalize in the moved context, to normal forms
    that are equal exactly when the original ones are. This is a consequence
    of soundness and completeness of the deep comparison, proved in
    [PCUICAlgoConvHybridInversion]; the legacy context change takes it as a
    parameter. *)
Definition IrrelevantTestMoveStatement {cf : checker_flags} (Σ : global_env_ext)
    {wfΣ : wf Σ} : Type :=
  forall Γ Δ ci p c brs (hc : cumul_ctx Σ Δ Γ) (hw : wf_local Σ Δ)
    (hb : ctx_bodies_eq Δ Γ) (d : irrelevant_case_data Σ Γ ci p c brs) nl nr,
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
    let d' := irrelevant_case_data_ctx hc hw d in
    ∑ nl' nr', deep_type Σ (ic_context d') (ic_left d') nl' d'.(ic_sort)
      × deep_type Σ (ic_context d') (ic_right d') nr' d'.(ic_sort)
      × (normal_form_eqb Σ nl' nr' = normal_form_eqb Σ nl nr).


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

(** Normalization derivations do NOT move along a conversion of the context
    on the nose: the type of a neutral is inferred from the declared type of
    its head variable, so the annotations of its normal form change when the
    declaration does.  What holds is the move up to comparator equality of the
    normal forms, proved after determinism ([PCUICNormalDet]). *)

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
