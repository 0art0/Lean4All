(* Distributed under the terms of the MIT license. *)
(** Injectivity and certified comparison interfaces.

    [Property1] states constructor agreement for weak-head normal types.
    [Property2App] states declarative injectivity of neutral applications.
    [DeclarativeNeutralInjectivity] also covers the other neutral heads,
    with no-confusion at positive result types.
    [CertifiedNeutralAppComparison] separately states equality of their
    certified normal forms. The latter is a completeness contract, rather
    than a declarative injectivity property. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICEquality PCUICGlobalEnv PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
Import TypingCertificates.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Both endpoints are sorted at the index of the comparison. *)
Definition sconv_pb {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ pb A B s : Type :=
  typing Σ Γ A (tSort s) × typing Σ Γ B (tSort s) ×
    cumulSpec0 typing Σ Γ pb A B (tSort s).

Definition sconv {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ A B s : Type :=
  sconv_pb Σ Γ Conv A B s.

Definition sconv_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ pb A B s}
    (h : sconv_pb Σ Γ pb A B s) : typing Σ Γ A (tSort s) := h.1.
Definition sconv_right {cf : checker_flags} {gc : GuardChecker} {Σ Γ pb A B s}
    (h : sconv_pb Σ Γ pb A B s) : typing Σ Γ B (tSort s) := h.2.1.
Definition sconv_conv {cf : checker_flags} {gc : GuardChecker} {Σ Γ pb A B s}
    (h : sconv_pb Σ Γ pb A B s) :
    cumulSpec0 typing Σ Γ pb A B (tSort s) := h.2.2.

(** A chain whose conversion steps are at the comparison [pb]; at [Conv] it
    is a [Chain].  Only the [Conv] instance is used downstream. *)
Definition pbstep {cf : checker_flags} {gc : GuardChecker} (pb : conv_pb) (Σ : global_env_ext)
  (Γ : context) (X Y : term) : Type :=
  ∑ s, @cumulSpec0 _ _ typing Σ Γ pb X Y (tSort s).

Inductive PbChain {cf : checker_flags} {gc : GuardChecker} (pb : conv_pb) (Σ : global_env_ext)
    (Γ : context) : term -> term -> Type :=
| pbchain_nil X : PbChain pb Σ Γ X X
| pbchain_cons X Y Z : pbstep pb Σ Γ X Y -> PbChain pb Σ Γ Y Z -> PbChain pb Σ Γ X Z
| pbchain_raise X s s' Z :
    typing Σ Γ X (tSort s) -> wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
    PbChain pb Σ Γ (tUp s s' X) Z -> PbChain pb Σ Γ X Z
| pbchain_lower X s s' Z :
    typing Σ Γ X (tSort s) -> wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
    PbChain pb Σ Γ X Z -> PbChain pb Σ Γ (tUp s s' X) Z.
Derive Signature for PbChain.

Lemma pbchain_chain {cf : checker_flags} {gc : GuardChecker} {Σ Γ X Z} :
  PbChain Conv Σ Γ X Z -> Chain Σ Γ X Z.
Proof.
  induction 1 as [X|X Y Z st ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH].
  - apply chain_nil.
  - exact (chain_cons st IH).
  - exact (chain_raise h w l IH).
  - exact (chain_lower h w l IH).
Qed.

Lemma chain_pbchain {cf : checker_flags} {gc : GuardChecker} pb {Σ Γ X Z} :
  Chain Σ Γ X Z -> PbChain pb Σ Γ X Z.
Proof.
  induction 1 as [X|X Y Z [s st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH].
  - apply pbchain_nil.
  - eapply pbchain_cons; [|exact IH]. exists s.
    now apply cumul_Sym, cumul_Sym.
  - exact (pbchain_raise _ _ _ _ _ _ _ h w l IH).
  - exact (pbchain_lower _ _ _ _ _ _ _ h w l IH).
Qed.

(** Constructor agreement for sorts, products, inductives, neutrals and
    stuck lifts.
    Product sorts are compared, and inductive arguments are compared along
    the declared telescope. *)
Inductive deep_type_ctor_agree {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (Γ : context) (pb : conv_pb) : term -> term -> Type :=
| dtca_Sort s s' :
    wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ pb s s' ->
    deep_type_ctor_agree Σ Γ pb (tSort s) (tSort s')
(* The domain sorts, like the codomain sorts, only agree in relevance
   and the domains are related by a chain ([cumul_up_dom], TO_REVIEW note
   37).  The codomain sorts only agree in relevance and the codomains are related by a chain under
   the left binder: a lift may sit on one codomain and not on the other
   ([cumul_up_Prod]), as for [dna_app] (TO_REVIEW 1.12, notes 18 and 23). *)
| dtca_Prod na na' sA sA' sB sB' A A' B B' :
    eq_binder_annot na na' ->
    relevance_of_sort sA = relevance_of_sort sA' -> wf_sort Σ sA' ->
    relevance_of_sort sB = relevance_of_sort sB' -> wf_sort Σ sB' ->
    Chain Σ Γ A A' ->
    PbChain pb Σ (Γ ,, vass na sA A) B B' ->
    deep_type_ctor_agree Σ Γ pb
      (tProd na sA sB A B) (tProd na' sA' sB' A' B')
| dtca_Ind i u u' args args' mdecl idecl :
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ args args' (List.rev (ind_telescope mdecl idecl u)) ->
    deep_type_ctor_agree Σ Γ pb (tInd i u args) (tInd i u' args')
| dtca_ne A B s :
    whne Σ Γ A -> whne Σ Γ B -> sconv Σ Γ A B s ->
    deep_type_ctor_agree Σ Γ pb A B
(** Two stuck lifts: the sorts compare and the codes convert at the source
    sort.  A stuck lift is not neutral, so [dtca_ne] does not cover it. *)
| dtca_Up s s' t t' A A' :
    compare_sort Σ Conv s t -> wf_sort Σ t ->
    compare_sort Σ Conv s' t' -> wf_sort Σ t' ->
    sconv Σ Γ A A' s ->
    deep_type_ctor_agree Σ Γ pb (tUp s s' A) (tUp t t' A').
Derive Signature for deep_type_ctor_agree.

(** Related sorted weak-head normal types have constructor agreement. *)
Definition DeepTypeCtorInjStatement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ pb A B s s' S,
    whnf Σ Γ A -> whnf Σ Γ B ->
    typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
    cumulSpec0 typing Σ Γ pb A B (tSort S) ->
    deep_type_ctor_agree Σ Γ pb A B.

Definition Property1 {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Type :=
  DeepTypeCtorInjStatement Σ.

(** Convertible neutrals have equal certified forms when both inferred
    type sorts are relevant. The derivations may use different types.
    Relevance is read from their stored sorts; proof neutrals are excluded. *)
Definition DeepNeutralInjStatement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ x y T n m Tx Ty sx sy,
    whne Σ Γ x -> whne Σ Γ y ->
    cumulSpec0 typing Σ Γ Conv x y T ->
    deep_neutral Σ Γ x n Tx sx ->
    deep_neutral Σ Γ y m Ty sy ->
    isSortRel sx Relevant -> isSortRel sy Relevant ->
    normal_form_eqb Σ n m = true.

Definition Property2 {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Type :=
  DeepNeutralInjStatement Σ.

(** Predicate and block agreement for neutral matches and fixpoints.  A
    match may store its return at a lifted sort ([cumul_case_up]) and a
    block its types ([cumul_fix_up], [cumul_cofix_up]), so these compare the
    sorts by relevance and the returns and types by a [Chain], as [dna_app]
    compares the stored domains and codomains (TO_REVIEW note 37).  The other
    components keep the comparisons of [cumul_predicate] and
    [cumul_mfixpoint]. *)
Definition chain_predicate {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ (p p' : predicate term) ptel :=
  cumul_ctx_inst (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices)) ptel ×
  Box (cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)) ×
  eq_context_upto_names p.(pcontext) p'.(pcontext) ×
  Chain Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn).

Definition chain_mfixpoint {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ (mfix mfix' : mfixpoint) :=
  All2 (fun d d' =>
    Chain Σ Γ d.(dtype) d'.(dtype) ×
    cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv d.(dbody) d'.(dbody)
      (lift0 #|fix_context mfix| d.(dtype)) ×
    Box (d.(rarg) = d'.(rarg)) ×
    Box (eq_binder_annot d.(dname) d'.(dname)) ×
    Box (relevance_of_sort d.(dsort) = relevance_of_sort d'.(dsort))
  ) mfix mfix'.

(** Declarative injectivity for neutral applications compared at a universe.
    Both heads are ordinary neutral heads, rather than stuck fixpoint spines.
    The inferred product on the left supplies the types of the components.
    Arguments may inhabit SProp; conversion of proofs remains admissible. *)
Definition NeutralAppInjStatement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ na na' sa sa' sb sb' A A' B B' f g a b r,
    isFixApp f = false -> isFixApp g = false ->
    whne Σ Γ (tApp na sa sb A B f a) ->
    whne Σ Γ (tApp na' sa' sb' A' B' g b) ->
    cumulSpec0 typing Σ Γ Conv
      (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b) (tSort r) ->
    cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb A B) ×
    cumulSpec0 typing Σ Γ Conv a b A.

Definition Property2App {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Type :=
  NeutralAppInjStatement Σ.

(** Retyping of the quotient reducts.  [cumul_quot_lift] and [cumul_quot_ind]
    carry the reduct's typing as a premise, and the computational relation,
    whose step rules carry no typing, has to recover it from the redex's: the
    matched node is typed at a [Quot] application that the [Quot.mk] node's
    own type is convertible to, and reading the element's type off that
    conversion is the injectivity of the neutral [Quot] spine,
    [Property2App], instantiated at the schema.  Stated once here in the form
    the residuals of [PCUICComputationalNormalSound] ask for; its reduction to
    [Property2App] is open, see [TO_REVIEW.md]. *)
Definition QuotReductRetyping {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  (forall Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B T,
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    typing Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) T ->
    typing Σ Γ (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)) T)
  × (forall Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B T,
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    principal_annotsb decl'.(cst_type)@[u'] [mk1; mk2; mk3] = true ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    typing Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) T ->
    typing Σ Γ (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)) T).

(** Positive types exclude function and record eta, and exclude proof
    irrelevance. A universe is positive, including the universe of SProp. *)
Inductive declarative_positive_type {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : term -> Type :=
| dpt_sort s : declarative_positive_type Σ Γ (tSort s)
| dpt_ind i u args mdecl idecl :
    declared_inductive Σ i mdecl idecl ->
    eta_record idecl = false ->
    isSortRel (idecl.(ind_sort)@[u]) Relevant ->
    declarative_positive_type Σ Γ (tInd i u args)
| dpt_neutral A s :
    whne Σ Γ A -> typing Σ Γ A (tSort s) ->
    isSortRel s Relevant -> declarative_positive_type Σ Γ A.
Derive Signature for declarative_positive_type.

(** Source-level head agreement. Applications and projections compare their
    neutral heads recursively; other components use declarative conversion.
    No normalization certificate or boolean normal-form comparison occurs in
    this relation. Applications include stuck
    fixpoint and cofixpoint spines, whose bare heads are covered by
    [dna_fix] and [dna_cofix]. *)
Inductive declarative_neutral_agree {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : term -> term -> Type :=
| dna_rel i : declarative_neutral_agree Σ Γ (tRel i) (tRel i)
| dna_const c u u' :
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    declarative_neutral_agree Σ Γ (tConst c u) (tConst c u')
| dna_app na na' sa sa' sb sb' A A' B B' f g a b :
    eq_binder_annot na na' ->
    (* The domains, like the codomains, are compared up to lifts: a product
       with a lifted domain converts with one without ([cumul_up_dom]), so a
       head may be stored at either (TO_REVIEW note 37). *)
    relevance_of_sort sa = relevance_of_sort sa' ->
    (* The codomain sorts agree by relevance only and the codomains are
       related by a chain under the left binder: a head may be stored at a
       product whose codomain is lifted (TO_REVIEW 1.12, note 18 (b)). *)
    relevance_of_sort sb = relevance_of_sort sb' ->
    Chain Σ Γ A A' ->
    Chain Σ (Γ ,, vass na sa A) B B' ->
    cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb A B) ->
    cumulSpec0 typing Σ Γ Conv a b A ->
    declarative_neutral_agree Σ Γ f g ->
    declarative_neutral_agree Σ Γ
      (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b)
| dna_case ci p p' c c' brs brs' typs indices mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    relevance_of_sort p.(psort) = relevance_of_sort p'.(psort) ->
    chain_predicate Σ Γ p p' (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
    cumulSpec0 typing Σ Γ Conv c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    cumul_branches (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      Γ p brs brs' typs ->
    declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci p' c' brs')
| dna_proj p u u' args args' s s' c c' mdecl idecl cdecl pdecl :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    compare_sort Σ Conv s s' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    cumul_ctx_inst (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      Γ args args' (List.rev (subst_instance u (ind_params mdecl : context))) ->
    cumulSpec0 typing Σ Γ Conv c c' (tInd p.(proj_ind) u args) ->
    declarative_neutral_agree Σ Γ c c' ->
    declarative_neutral_agree Σ Γ
      (tProj p u args s c) (tProj p u' args' s' c')
| dna_fix mfix mfix' idx :
    chain_mfixpoint Σ Γ mfix mfix' ->
    declarative_neutral_agree Σ Γ (tFix mfix idx) (tFix mfix' idx)
| dna_cofix mfix mfix' idx :
    chain_mfixpoint Σ Γ mfix mfix' ->
    declarative_neutral_agree Σ Γ (tCoFix mfix idx) (tCoFix mfix' idx)
| dna_prim p p' :
    cumul_prims (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_universe Σ Conv) Γ p p' ->
    declarative_neutral_agree Σ Γ (tPrim p) (tPrim p').
Derive Signature for declarative_neutral_agree.

(** Opaque heads include weak-head neutrals and cofixpoint spines. CoFix
    belongs here for comparison even though it is a value in normalization. *)
Inductive declarative_opaque_head {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : term -> Type :=
| doh_neutral t : whne Σ Γ t -> declarative_opaque_head Σ Γ t
| doh_cofix defs idx args :
    declarative_opaque_head Σ Γ (mkApps (tCoFix defs idx) args)
| doh_prim p : declarative_opaque_head Σ Γ (tPrim p).

(** Declarative head injectivity and no-confusion at positive result types.
    The domain includes opaque cofixpoint heads as well as neutrals. This
    hypothesis supplies cofixpoint block and spine injectivity; it does not
    assert any equality of computed normal forms. *)
Definition DeclarativeNeutralInjectivity {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ x y T,
    declarative_positive_type Σ Γ T ->
    declarative_opaque_head Σ Γ x -> declarative_opaque_head Σ Γ y ->
    cumulSpec0 typing Σ Γ Conv x y T ->
    declarative_neutral_agree Σ Γ x y.

(** Restriction of opaque-head injectivity to computational neutrals. *)
Lemma declarative_neutral_injectivity {cf : checker_flags} {gc : GuardChecker}
    {Σ} (opaqueInjective : DeclarativeNeutralInjectivity Σ) Γ x y T :
  declarative_positive_type Σ Γ T ->
  whne Σ Γ x -> whne Σ Γ y ->
  cumulSpec0 typing Σ Γ Conv x y T ->
  declarative_neutral_agree Σ Γ x y.
Proof.
  intros positive neutral neutral' converted.
  exact (opaqueInjective Γ x y T positive
    (doh_neutral Σ Γ x neutral) (doh_neutral Σ Γ y neutral') converted).
Qed.

Lemma declarative_neutral_rel_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ i y} :
  declarative_neutral_agree Σ Γ (tRel i) y -> y = tRel i.
Proof. intro h. dependent destruction h. reflexivity. Qed.

Lemma declarative_neutral_const_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ c u y} :
  declarative_neutral_agree Σ Γ (tConst c u) y ->
  ∑ u', (y = tConst c u') ×
    cmp_universe_instance (compare_universe Σ Conv) u u'.
Proof. intro h. dependent destruction h. exists u'. split; [reflexivity|assumption]. Qed.

Lemma declarative_neutral_app_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ na sa sb A B f a y} :
  declarative_neutral_agree Σ Γ (tApp na sa sb A B f a) y ->
  ∑ na' sa' sb' A' B' g b,
    (y = tApp na' sa' sb' A' B' g b) ×
    eq_binder_annot na na' ×
    relevance_of_sort sa = relevance_of_sort sa' ×
    relevance_of_sort sb = relevance_of_sort sb' ×
    Chain Σ Γ A A' ×
    Chain Σ (Γ ,, vass na sa A) B B' ×
    cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb A B) ×
    cumulSpec0 typing Σ Γ Conv a b A ×
    declarative_neutral_agree Σ Γ f g.
Proof.
  intro h. dependent destruction h.
  exists na', sa', sb', A', B', g, b.
  repeat first [assumption | reflexivity | split].
Qed.

(** Distinct neutral node constructors cannot agree. *)
Definition declarative_neutral_head (t : term) : nat :=
  match t with
  | tRel _ => 1
  | tConst _ _ => 2
  | tApp _ _ _ _ _ _ _ => 3
  | tCase _ _ _ _ => 4
  | tProj _ _ _ _ _ => 5
  | tFix _ _ => 6
  | tCoFix _ _ => 7
  | _ => 0
  end.

Lemma declarative_neutral_head_agreement {cf : checker_flags} {gc : GuardChecker} {Σ Γ x y} :
  declarative_neutral_agree Σ Γ x y ->
  declarative_neutral_head x = declarative_neutral_head y.
Proof. intro h. destruct h; reflexivity. Qed.

(** Recursive application head agreement also distinguishes ordinary
    applications from stuck fixpoint spines. *)
Lemma declarative_neutral_fix_head_agreement {cf : checker_flags} {gc : GuardChecker} {Σ Γ x y} :
  declarative_neutral_agree Σ Γ x y -> isFixApp x = isFixApp y.
Proof.
  intro h. induction h; try reflexivity.
  unfold isFixApp, head, decompose_app in *.
  cbn [decompose_app_rec]. rewrite !fst_decompose_app_rec. exact IHh.
Qed.

Lemma declarative_neutral_proj_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ p u args s c y} :
  declarative_neutral_agree Σ Γ (tProj p u args s c) y ->
  ∑ u' args' s' c' mdecl idecl cdecl pdecl,
    (y = tProj p u' args' s' c') ×
    declared_projection Σ p mdecl idecl cdecl pdecl ×
    compare_sort Σ Conv s s' ×
    cmp_universe_instance (compare_universe Σ Conv) u u' ×
    cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ args args' (List.rev (subst_instance u (ind_params mdecl : context))) ×
    cumulSpec0 typing Σ Γ Conv c c' (tInd p.(proj_ind) u args).
Proof.
  intro h. dependent destruction h.
  exists u', args', s', c', mdecl, idecl, cdecl, pdecl.
  repeat first [assumption | reflexivity | split].
Qed.

(** Projection head agreement recurses through the neutral scrutinee,
    including when its record type admits eta expansion. *)
Lemma declarative_neutral_proj_head_agreement {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ p u u' args args' s s' c c'} :
  declarative_neutral_agree Σ Γ
    (tProj p u args s c) (tProj p u' args' s' c') ->
  declarative_neutral_agree Σ Γ c c'.
Proof. intro agreement. dependent destruction agreement. assumption. Qed.

Lemma declarative_neutral_case_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ ci p c brs y} :
  declarative_neutral_agree Σ Γ (tCase ci p c brs) y ->
  ∑ p' c' brs' typs indices mdecl idecl,
    (y = tCase ci p' c' brs') ×
    declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    relevance_of_sort p.(psort) = relevance_of_sort p'.(psort) ×
    chain_predicate Σ Γ p p' (List.rev (ind_telescope mdecl idecl p.(puinst))) ×
    cumulSpec0 typing Σ Γ Conv c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ×
    cumul_branches (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ p brs brs' typs.
Proof.
  intro h. dependent destruction h.
  exists p', c', brs', typs, indices, mdecl, idecl.
  repeat first [assumption | reflexivity | split].
Qed.

Lemma declarative_neutral_fix_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ mfix idx y} :
  declarative_neutral_agree Σ Γ (tFix mfix idx) y ->
  ∑ mfix', (y = tFix mfix' idx) ×
    chain_mfixpoint Σ Γ mfix mfix'.
Proof.
  intro h. dependent destruction h.
  exists mfix'. split; [reflexivity|assumption].
Qed.

(** Cofixpoint agreement fixes the selected definition and compares the
    recursive block in the left context. *)
Lemma declarative_neutral_cofix_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ mfix idx y} :
  declarative_neutral_agree Σ Γ (tCoFix mfix idx) y ->
  ∑ mfix', (y = tCoFix mfix' idx) ×
    chain_mfixpoint Σ Γ mfix mfix'.
Proof.
  intro h. dependent destruction h.
  exists mfix'. split; [reflexivity|assumption].
Qed.

Lemma declarative_neutral_prim_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ p y} :
  declarative_neutral_agree Σ Γ (tPrim p) y ->
  ∑ p', (y = tPrim p') ×
    cumul_prims (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      (compare_universe Σ Conv) Γ p p'.
Proof.
  intro h. dependent destruction h.
  exists p'. split; [reflexivity|assumption].
Qed.

Lemma declarative_neutral_injectivity_no_confusion {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ x y T} (injective : DeclarativeNeutralInjectivity Σ) :
  declarative_positive_type Σ Γ T ->
  whne Σ Γ x -> whne Σ Γ y ->
  cumulSpec0 typing Σ Γ Conv x y T ->
  declarative_neutral_head x = declarative_neutral_head y.
Proof.
  intros positive neutral neutral' converted.
  exact (declarative_neutral_head_agreement
    (declarative_neutral_injectivity injective Γ x y T positive neutral neutral' converted)).
Qed.

Lemma declarative_neutral_injectivity_application {cf : checker_flags} {gc : GuardChecker} Σ :
  DeclarativeNeutralInjectivity Σ -> Property2App Σ.
Proof.
  intros injective Γ na na' sa sa' sb sb' A A' B B' f g a b r
    ordinary ordinary' neutral neutral' converted.
  pose proof (declarative_neutral_injectivity injective Γ _ _ (tSort r) (dpt_sort Σ Γ r)
    neutral neutral' converted) as agreement.
  dependent destruction agreement. split; assumption.
Qed.

(** Certified comparison of neutral application nodes at a universe.
    The two inferred types may differ, and both stored type sorts must be
    relevant. The comparison includes the heads, annotations, and argument
    forms, allowing a fresh neutral function to observe normalized arguments. *)
Definition CertifiedNeutralAppComparisonStatement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ x y r n m Tx Ty sx sy,
    isApp x = true -> isApp y = true ->
    whne Σ Γ x -> whne Σ Γ y ->
    cumulSpec0 typing Σ Γ Conv x y (tSort r) ->
    deep_neutral Σ Γ x n Tx sx ->
    deep_neutral Σ Γ y m Ty sy ->
    isSortRel sx Relevant -> isSortRel sy Relevant ->
    normal_form_eqb Σ n m = true.

Definition CertifiedNeutralAppComparison {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Type :=
  CertifiedNeutralAppComparisonStatement Σ.

Lemma deep_whne_not_sort {cf : checker_flags} {gc : GuardChecker} Σ Γ s :
  whne Σ Γ (tSort s) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_product {cf : checker_flags} {gc : GuardChecker} Σ Γ na sA sB A B :
  whne Σ Γ (tProd na sA sB A B) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_ind {cf : checker_flags} {gc : GuardChecker} Σ Γ i u args :
  whne Σ Γ (tInd i u args) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_up {cf : checker_flags} {gc : GuardChecker} Σ Γ s s' A :
  whne Σ Γ (tUp s s' A) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_sort_agreement {cf : checker_flags} {gc : GuardChecker} {Σ Γ pb s s'} :
  deep_type_ctor_agree Σ Γ pb (tSort s) (tSort s') ->
  compare_sort Σ pb s s'.
Proof.
  intro h. dependent destruction h.
  - assumption.
  - exfalso. now eapply deep_whne_not_sort.
Qed.

Lemma deep_product_agreement {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ pb na na' sA sA' sB sB' A A' B B'} :
  deep_type_ctor_agree Σ Γ pb
    (tProd na sA sB A B) (tProd na' sA' sB' A' B') ->
  eq_binder_annot na na' ×
    relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
    relevance_of_sort sB = relevance_of_sort sB' × wf_sort Σ sB' ×
    Chain Σ Γ A A' ×
    PbChain pb Σ (Γ ,, vass na sA A) B B'.
Proof.
  intro h. dependent destruction h.
  - exact (e, (e0, (w, (e1, (w0, (c, p)))))).
  - exfalso. now eapply deep_whne_not_product.
Qed.

Lemma deep_product_agreement_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ pb na sA sB A B Y} :
  deep_type_ctor_agree Σ Γ pb (tProd na sA sB A B) Y ->
  ∑ na' sA' sB' A' B',
    (Y = tProd na' sA' sB' A' B') × eq_binder_annot na na' ×
      relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
      relevance_of_sort sB = relevance_of_sort sB' × wf_sort Σ sB' ×
      Chain Σ Γ A A' ×
      PbChain pb Σ (Γ ,, vass na sA A) B B'.
Proof.
  intro h. dependent destruction h.
  - exists na', sA', sB', A', B'.
    exact (eq_refl, (e, (e0, (w, (e1, (w0, (c, p))))))).
  - exfalso. now eapply deep_whne_not_product.
Qed.

Lemma deep_ind_agreement_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ pb i u args Y} :
  deep_type_ctor_agree Σ Γ pb (tInd i u args) Y ->
  ∑ u' args' mdecl idecl,
    (Y = tInd i u' args') × declared_inductive Σ i mdecl idecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance (compare_universe Σ Conv) u u' ×
      cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
        Γ args args' (List.rev (ind_telescope mdecl idecl u)).
Proof.
  intro h. dependent destruction h.
  - exists u', args', mdecl, idecl.
    exact (eq_refl, (d, (c, (c0, (c1, c2))))).
  - exfalso. now eapply deep_whne_not_ind.
Qed.

Section Property1Consequences.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.
Context (hInj : Property1 Σ).

Lemma property1_sort Γ pb s s' r r' S :
  whnf Σ Γ (tSort s) -> whnf Σ Γ (tSort s') ->
  typing Σ Γ (tSort s) (tSort r) ->
  typing Σ Γ (tSort s') (tSort r') ->
  cumulSpec0 typing Σ Γ pb (tSort s) (tSort s') (tSort S) ->
  compare_sort Σ pb s s'.
Proof.
  intros w w' ht ht' hc.
  exact (deep_sort_agreement (hInj Γ pb _ _ r r' S w w' ht ht' hc)).
Qed.

Lemma property1_product_left Γ pb na sA sB A B Y r r' S :
  whnf Σ Γ (tProd na sA sB A B) -> whnf Σ Γ Y ->
  typing Σ Γ (tProd na sA sB A B) (tSort r) ->
  typing Σ Γ Y (tSort r') ->
  cumulSpec0 typing Σ Γ pb (tProd na sA sB A B) Y (tSort S) ->
  ∑ na' sA' sB' A' B',
    (Y = tProd na' sA' sB' A' B') × eq_binder_annot na na' ×
      relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
      relevance_of_sort sB = relevance_of_sort sB' × wf_sort Σ sB' ×
      Chain Σ Γ A A' ×
      PbChain pb Σ (Γ ,, vass na sA A) B B'.
Proof.
  intros w w' ht ht' hc.
  exact (deep_product_agreement_left
    (hInj Γ pb _ _ r r' S w w' ht ht' hc)).
Qed.

Lemma property1_ind_left Γ pb i u args Y r r' S :
  whnf Σ Γ (tInd i u args) -> whnf Σ Γ Y ->
  typing Σ Γ (tInd i u args) (tSort r) ->
  typing Σ Γ Y (tSort r') ->
  cumulSpec0 typing Σ Γ pb (tInd i u args) Y (tSort S) ->
  ∑ u' args' mdecl idecl,
    (Y = tInd i u' args') × declared_inductive Σ i mdecl idecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance (compare_universe Σ Conv) u u' ×
      cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
        Γ args args' (List.rev (ind_telescope mdecl idecl u)).
Proof.
  intros w w' ht ht' hc.
  exact (deep_ind_agreement_left
    (hInj Γ pb _ _ r r' S w w' ht ht' hc)).
Qed.
(** Product injectivity compares binder annotations; the domain sorts
    agree in relevance and the domains are chain related ([cumul_up_dom]);
    the codomain sorts agree in relevance and the codomains
    are chain related in the domain context. *)
Lemma property1_product_injective Γ na na' sA sA' sB sB' A A' B B' r r' S :
  typing Σ Γ (tProd na sA sB A B) (tSort r) ->
  typing Σ Γ (tProd na' sA' sB' A' B') (tSort r') ->
  cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na' sA' sB' A' B') (tSort S) ->
  eq_binder_annot na na' ×
    relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
    relevance_of_sort sB = relevance_of_sort sB' × wf_sort Σ sB' ×
    Chain Σ Γ A A' ×
    Chain Σ (Γ ,, vass na sA A) B B'.
Proof.
  intros ht ht' hc.
  destruct (property1_product_left Γ Conv na sA sB A B
    (tProd na' sA' sB' A' B') r r' S
    (dn_whnf_prod _ _ _ _ _ _ _) (dn_whnf_prod _ _ _ _ _ _ _) ht ht' hc)
    as [na0 [sA0 [sB0 [A0 [B0 [e [en [ca [wa [cb [wb [sa sb]]]]]]]]]]]].
  injection e as e1 e2 e3 e4 e5. subst na0 sA0 sB0 A0 B0.
  exact (en, (ca, (wa, (cb, (wb, (sa, pbchain_chain sb)))))).
Qed.

(** Inductive injectivity compares universe instances and argument lists
    along the declared telescope. *)
Lemma property1_ind_injective Γ i u u' args args' r r' S :
  typing Σ Γ (tInd i u args) (tSort r) ->
  typing Σ Γ (tInd i u' args') (tSort r') ->
  cumulSpec0 typing Σ Γ Conv (tInd i u args) (tInd i u' args') (tSort S) ->
  ∑ mdecl idecl,
    declared_inductive Σ i mdecl idecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance (compare_universe Σ Conv) u u' ×
      cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
        Γ args args' (List.rev (ind_telescope mdecl idecl u)).
Proof.
  intros ht ht' hc.
  destruct (property1_ind_left Γ Conv i u args (tInd i u' args') r r' S
    (dn_whnf_ind _ _ _ _ _) (dn_whnf_ind _ _ _ _ _) ht ht' hc)
    as [u0 [args0 [md [id [e [hd [cu [cu' [ce cw]]]]]]]]].
  injection e as e1 e2. subst u0 args0.
  exists md, id. exact (hd, (cu, (cu', (ce, cw)))).
Qed.

(** [Property1] separates products from applied inductives in both
    orientations. *)
Lemma property1_prod_not_ind Γ na sA sB A B i u l r r' S :
  typing Σ Γ (tProd na sA sB A B) (tSort r) ->
  typing Σ Γ (tInd i u l) (tSort r') ->
  cumulSpec0 typing Σ Γ Conv (tProd na sA sB A B) (tInd i u l) (tSort S) ->
  False.
Proof.
  intros ht ht' hc.
  destruct (property1_product_left Γ Conv na sA sB A B (tInd i u l) r r' S
    (dn_whnf_prod _ _ _ _ _ _ _) (dn_whnf_ind _ _ _ _ _) ht ht' hc)
    as [na' [sA' [sB' [A' [B' [e _]]]]]].
  discriminate e.
Qed.

Lemma property1_ind_not_prod Γ i u l na sA sB A B r r' S :
  typing Σ Γ (tInd i u l) (tSort r) ->
  typing Σ Γ (tProd na sA sB A B) (tSort r') ->
  cumulSpec0 typing Σ Γ Conv (tInd i u l) (tProd na sA sB A B) (tSort S) ->
  False.
Proof.
  intros ht ht' hc.
  destruct (property1_ind_left Γ Conv i u l (tProd na sA sB A B) r r' S
    (dn_whnf_ind _ _ _ _ _) (dn_whnf_prod _ _ _ _ _ _ _) ht ht' hc)
    as [u' [l' [md [id [e _]]]]].
  discriminate e.
Qed.

(** Convertible applied inductives have the same inductive identifier. *)
Lemma property1_ind_same Γ i j u u' l l' r r' S :
  typing Σ Γ (tInd i u l) (tSort r) ->
  typing Σ Γ (tInd j u' l') (tSort r') ->
  cumulSpec0 typing Σ Γ Conv (tInd i u l) (tInd j u' l') (tSort S) ->
  i = j.
Proof.
  intros ht ht' hc.
  destruct (property1_ind_left Γ Conv i u l (tInd j u' l') r r' S
    (dn_whnf_ind _ _ _ _ _) (dn_whnf_ind _ _ _ _ _) ht ht' hc)
    as [u0 [l0 [md [id [e _]]]]].
  now injection e as e1 e2.
Qed.

End Property1Consequences.
