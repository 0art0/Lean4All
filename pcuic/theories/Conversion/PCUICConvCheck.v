(* Distributed under the terms of the MIT license. *)
(* Formerly Conversion/PCUICAlgoConv.v. *)

(** Type-directed algorithmic conversion using [PCUICWeakHead]. Reduction
   exposes weak-head forms; structural comparison handles function and record
   eta and proof irrelevance. The active judgments are in
   [PCUICAlgoConv]; the declarations below name the properties used by
   the legacy metatheory. Longer notes:
   [proof-commentary-legacy.md#pcuicalgoconv]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction
     PCUICContextConversionTyp.
(** [PCUICNormal] first: both it and [PCUICWeakHead] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICWeakHead.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(** [Alli] is used as a nested premise by [cd_eta_record] below.  Utils'
    All_Forall.v leaves [Scheme All for Alli.] commented out, and without it
    Rocq's [Scheme Induction] cannot thread an induction hypothesis through
    that premise.  Registering it here (a local declaration; no repo file is
    touched) is what makes [conv_mutrect] usable at [cd_eta_record]. *)
Scheme All for Alli.

(* Typed reduction records a typing witness at every intermediate term,
   including the endpoint. These witnesses let conversion soundness consume
   the sequence without first deriving subject reduction. *)

Inductive red_typed_check {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (A : term) : term -> term -> Type :=
| red_typed_refl t : typing Σ Γ t A -> red_typed_check typing Σ Γ A t t
| red_typed_step t v u :
    typing Σ Γ t A ->
    (* The DETERMINISTIC weak head step, not an arbitrary [red1].  With an
       arbitrary step a term has many weak head normal forms and [cc_red]
       determines nothing; with this one it has at most one, by
       [whred1_det] and [whnf_whred1].  Everything [whred1] does is a [red1]
       step ([whred1_red1]), so the relation only shrinks. *)
    whred1 Σ Γ t v ->
    red_typed_check typing Σ Γ A v u ->
    red_typed_check typing Σ Γ A t u.

(* ========================================================================== *)
(** * The four judgements                                                     *)
(* ========================================================================== *)

Reserved Notation " Σ ;;; Γ ⊢ t ≤A↑[ pb ] u : A " (at level 50, Γ, t, u at next level,
  format "Σ  ;;;  Γ  ⊢  t  ≤A↑[ pb ]  u : A ").
Reserved Notation " Σ ;;; Γ ⊢ t ≤A↓[ pb ] u : A " (at level 50, Γ, t, u at next level,
  format "Σ  ;;;  Γ  ⊢  t  ≤A↓[ pb ]  u : A ").
Reserved Notation " Σ ;;; Γ ⊢ t ~A↑[ pb ] u ▹ A " (at level 50, Γ, t, u at next level,
  format "Σ  ;;;  Γ  ⊢  t  ~A↑[ pb ]  u  ▹  A ").
Reserved Notation " Σ ;;; Γ ⊢ t ~A↓[ pb ] u ▹ A " (at level 50, Γ, t, u at next level,
  format "Σ  ;;;  Γ  ⊢  t  ~A↓[ pb ]  u  ▹  A ").

(** Compare argument spines against the head's declared type, threading the
   residual type through each application. Canonical inductive and
   constructor heads need this relation because neutral application
   comparison cannot decompose them. *)
Inductive conv_spine (R : context -> term -> term -> term -> Type)
                    (S : context -> term -> term -> Type) (Γ : context)
  : term -> list term -> list term -> term -> Type :=
| cs_nil T : conv_spine R S Γ T [] [] T
| cs_cons na A B a a' args args' T s :
    S Γ (tProd na A B) (tSort s) ->
    R Γ a a' A ->
    conv_spine R S Γ (B {0 := a}) args args' T ->
    conv_spine R S Γ (tProd na A B) (a :: args) (a' :: args') T
(** A let consumes no argument. Typed zeta reduction exposes the remaining
    telescope without a recursive comparison of the type with itself. *)
| cs_let na b B U args args' T s :
    S Γ (tLetIn na b B U) (tSort s) ->
    S Γ (U {0 := b}) (tSort s) ->
    conv_spine R S Γ (U {0 := b}) args args' T ->
    conv_spine R S Γ (tLetIn na b B U) args args' T.
Scheme All for conv_spine.
Derive Signature for conv_spine.

Lemma conv_spine_impl {R R' S Γ T args args' T'} :
  conv_spine R S Γ T args args' T' ->
  (forall Δ t u A, R Δ t u A -> R' Δ t u A) ->
  conv_spine R' S Γ T args args' T'.
Proof.
  intros h hR. induction h; econstructor; eauto.
Defined.

Lemma conv_spine_length {R S Γ T args args' T'} :
  conv_spine R S Γ T args args' T' -> #|args| = #|args'|.
Proof. induction 1; cbn; congruence. Qed.

(** The same implication, but consuming the DEPENDENT lifting
    [conv_spine_all] that [Scheme] hands to the induction principle of
    [check_whnf].  This is the shape every proof by induction on the
    conversion needs at [cd_Ind] and [cd_Construct]. *)
Lemma conv_spine_all_impl {R S R' Γ T args args' T'}
  {PR : forall Δ t u A, R Δ t u A -> Type}
  {PS : forall Δ t u, S Δ t u -> Type}
  {h : conv_spine R S Γ T args args' T'} :
  conv_spine_all R PR S PS Γ T args args' T' h ->
  (forall Δ t u A (r : R Δ t u A), PR Δ t u A r -> R' Δ t u A) ->
  conv_spine R' S Γ T args args' T'.
Proof.
  intros hall hR. induction hall; econstructor; eauto.
Defined.

(** Mapping the dependent lifting itself, without collapsing it: what a proof
    needs when it has to hand the per-argument induction hypotheses on to
    something else, as (O5) hands them to the spine swap. *)
Lemma conv_spine_all_dep_impl {R S Γ T args args' T'}
  {PR PR' : forall Δ t u A, R Δ t u A -> Type}
  {PS : forall Δ t u, S Δ t u -> Type}
  {h : conv_spine R S Γ T args args' T'} :
  conv_spine_all R PR S PS Γ T args args' T' h ->
  (forall Δ t u A (r : R Δ t u A), PR Δ t u A r -> PR' Δ t u A r) ->
  conv_spine_all R PR' S PS Γ T args args' T' h.
Proof.
  intros hall hR. induction hall; econstructor; eauto.
Defined.

(** The same, moving the ambient context as well: what (O12) needs, where the
    spine has to be rebuilt in a converted context. *)
Lemma conv_spine_all_move {R S R' S' Γ Δ T args args' T'}
  {PR : forall Δ0 t u A, R Δ0 t u A -> Type}
  {PS : forall Δ0 t u, S Δ0 t u -> Type}
  {h : conv_spine R S Γ T args args' T'} :
  conv_spine_all R PR S PS Γ T args args' T' h ->
  (forall t u A (r : R Γ t u A), PR Γ t u A r -> R' Δ t u A) ->
  (forall t u, S Γ t u -> S' Δ t u) ->
  conv_spine R' S' Δ T args args' T'.
Proof.
  intros hall hR hS. induction hall; econstructor; eauto.
Defined.

Local Unset Elimination Schemes.

(** ** check_conv: reduce the type and both terms, then dispatch.
    logrel-mltt's [_⊢_[conv↑]_∷_]. *)

Inductive check_conv {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=

| cc_red : forall t u A B t' u' s,
    typing Σ Γ A (tSort s) ->
    red_typed_check typing Σ Γ (tSort s) A B ->  whnf Σ Γ B ->
    red_typed_check typing Σ Γ B t t' ->         whnf Σ Γ t' ->
    red_typed_check typing Σ Γ B u u' ->         whnf Σ Γ u' ->
    Σ ;;; Γ ⊢ t' ≤A↓[pb] u' : B ->
    Σ ;;; Γ ⊢ t ≤A↑[pb] u : A

(** ** check_whnf: the type and both terms are weak head normal.
    logrel-mltt's [_⊢_[conv↓]_∷_]. *)

with check_whnf {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=

(* Inject neutral comparison at a separately supplied neutral type. Both
   subjects must be neutral: a fixpoint application may reduce even when its
   head is neutral. There is no general reflexivity constructor. *)
| cd_ne : forall t u A M,
    typing Σ Γ t A ->
    typing Σ Γ u A ->
    whne Σ Γ A ->
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ~A↓[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ t ≤A↓[pb] u : A

(** Neutral types are compared at a sort by a separate rule. Leave the neutral
   comparison's inferred type existential so conversion of the expected sort
   does not syntactically constrain it. *)
| cd_ne_type : forall t u s M,
    typing Σ Γ t (tSort s) ->
    typing Σ Γ u (tSort s) ->
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ~A↓[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ t ≤A↓[pb] u : tSort s

(** Compare neutral terms at applied inductive types. The inferred type
   remains existential, allowing conversion of the expected inductive type;
   record eta covers only the record case. *)
| cd_ne_ind : forall t u i univ args M,
    typing Σ Γ t (mkApps (tInd i univ) args) ->
    typing Σ Γ u (mkApps (tInd i univ) args) ->
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ~A↓[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ t ≤A↓[pb] u : mkApps (tInd i univ) args

(* Proof irrelevance compares arbitrary terms at an irrelevant type. A
   checker can resolve overlap by testing the normalized type's irrelevance
   before inspecting the terms. *)
| cd_PI : forall t u A,
    typing Σ Γ t A ->
    typing Σ Γ u A ->
    is_irrelevant typing Σ Γ A ->
    Σ ;;; Γ ⊢ t ≤A↓[pb] u : A

(* --- eta for functions.  [cumul_η_fun] plus the whnf guards that are
       logrel-mltt's [Function f] / [Function g].  This subsumes
       [cumul_Lambda]: at a product type eta is the only rule. ------------- *)
| cd_eta_fun : forall na t u A B,
    lift_typing typing Σ Γ (j_vass na A) ->
    typing Σ Γ t (tProd na A B) ->
    typing Σ Γ u (tProd na A B) ->
    whnf Σ Γ t -> whnf Σ Γ u ->
    Σ ;;; Γ ,, vass na A ⊢ tApp (lift0 1 t) (tRel 0) ≤A↑[Conv] tApp (lift0 1 u) (tRel 0) : B ->
    Σ ;;; Γ ⊢ t ≤A↓[pb] u : tProd na A B

(* Record eta compares projections pairwise at their declared result types.
   [EtaRecordPairwiseStatement] connects this rule to declarative conversion
   of reconstructed records. *)
| cd_eta_record : forall t u p mdecl idecl cdecl pdecl univ args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    let ind := p.(proj_ind) in
    let nargs := mdecl.(ind_npars) in
    #|args| = nargs ->
    typing Σ Γ t (mkApps (tInd ind univ) args) ->
    typing Σ Γ u (mkApps (tInd ind univ) args) ->
    whnf Σ Γ t -> whnf Σ Γ u ->
    Alli (fun i pd =>
            Σ ;;; Γ ⊢ tProj (mkProjection ind nargs i) t
                 ≤A↑[Conv] tProj (mkProjection ind nargs i) u
                 : subst0 (t :: List.rev args) pd.(proj_type)@[univ])
         0 idecl.(ind_projs) ->
    Σ ;;; Γ ⊢ t ≤A↓[pb] u : mkApps (tInd ind univ) args

(* Keep the conclusion sort independent of the right subject's syntax.
   Semantic universe equality permits reindexing through [cumul_Cumul] and
   supports symmetry and type conversion. *)
| cd_Sort : forall s s' S,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    wf_sort Σ s -> wf_sort Σ s' -> wf_sort Σ S ->
    compare_sort Σ Conv s s' ->
    compare_sort Σ Conv (Sort.super s') S ->
    Σ ;;; Γ ⊢ tSort s ≤A↓[pb] tSort s' : tSort S

(* Mirror the right domain's binder judgment for symmetry. Relate the
   product's sort to the expected sort semantically, allowing conversion of
   the conclusion index. *)
| cd_Prod : forall na na' a a' b b' s1 s2 S,
    eq_binder_annot na na' ->
    lift_typing typing Σ Γ (j_vass_s na a s1) ->
    lift_typing typing Σ Γ (j_vass_s na' a' s1) ->
    wf_sort Σ (Sort.sort_of_product s1 s2) -> wf_sort Σ S ->
    compare_sort Σ Conv (Sort.sort_of_product s1 s2) S ->
    Σ ;;; Γ ⊢ a ≤A↑[Conv] a' : tSort s1 ->
    Σ ;;; Γ ,, vass na a ⊢ b ≤A↑[pb] b' : tSort s2 ->
    Σ ;;; Γ ⊢ tProd na a b ≤A↓[pb] tProd na' a' b' : tSort S

(* Compare inductive instances pointwise at [Conv] and arguments against the
   declared arity. Relate the spine's final sort to the expected sort by
   universe equality, allowing conversion of the conclusion type. *)
| cd_Ind : forall i u u' s S args args' mdecl idecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤A↑[Conv] v : A) (typing Σ) Γ
      (idecl.(ind_type)@[u]) args args' (tSort s) ->
    wf_sort Σ s -> wf_sort Σ S ->
    compare_sort Σ Conv s S ->
    typing Σ Γ (mkApps (tInd i u) args) (tSort S) ->
    typing Σ Γ (mkApps (tInd i u') args') (tSort S) ->
    Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤A↓[pb] mkApps (tInd i u') args' : tSort S

(* Compare constructor arguments along the declared telescope, then reindex
   its result type to the expected type. Both subject typings are retained
   for symmetry. *)
| cd_Construct : forall i k u u' A T s args args' mdecl idecl cdecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine (fun Δ t v A0 => Σ ;;; Δ ⊢ t ≤A↑[Conv] v : A0) (typing Σ) Γ
      (type_of_constructor mdecl cdecl (i, k) u) args args' T ->
    typing Σ Γ A (tSort s) ->
    Σ ;;; Γ ⊢ T ≤A↑[Conv] A : tSort s ->
    typing Σ Γ (mkApps (tConstruct i k u) args) A ->
    typing Σ Γ (mkApps (tConstruct i k u') args') A ->
    Σ ;;; Γ ⊢ mkApps (tConstruct i k u) args ≤A↓[pb] mkApps (tConstruct i k u') args' : A

(* Compare cofixpoints at the weak-head layer: they are values and unfold
   only under case or projection. Allow an arbitrary expected type related to
   the declared type so the rule supports type conversion. *)
| cd_CoFix : forall mfix mfix' idx decl A s,
    nth_error mfix idx = Some decl ->
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
    wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤A↑[Conv] u : A) Γ mfix mfix' ->
    typing Σ Γ A (tSort s) ->
    Σ ;;; Γ ⊢ decl.(dtype) ≤A↑[Conv] A : tSort s ->
    Σ ;;; Γ ⊢ tCoFix mfix idx ≤A↓[pb] tCoFix mfix' idx : A

(** ** check_ne: the spine walk on neutrals, INFERRING the type.
    logrel-mltt's [_⊢_~_↑_].  [pb] is inert here and always instantiated at
    [Conv]; it is a parameter only because Rocq requires the members of a
    mutual inductive to share their parameters. *)

with check_ne {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=

(* logrel-mltt's [var-refl], verbatim:

     var-refl : Γ ⊢ var x ∷ A -> x ≡ y -> Γ ⊢ var x ~ var y ↑ A

   The type comes from a TYPING premise and not from [nth_error Γ n].  That is
   the reference's own choice and it is kept deliberately; see the discussion
   at (O14), which records why reading the type off the context is the wrong
   repair for the non-principality it causes.  Two things it buys here.  The
   inferred type does not move under context conversion, so (O12) can be
   stated with the inferred type fixed, and the [cn_Rel] case of (O12) closes
   by [context_cumulativity_typing] alone, a typing premise being closed under
   conversion of its type by [type_Cumul]. *)
| cn_Rel : forall n A,
    typing Σ Γ (tRel n) A ->
    Σ ;;; Γ ⊢ tRel n ~A↑[pb] tRel n ▹ A

| cn_Const : forall c decl u u',
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constant Σ c decl ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    consistent_instance_ext Σ decl.(cst_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    Σ ;;; Γ ⊢ tConst c u ~A↑[pb] tConst c u' ▹ decl.(cst_type)@[u]

(* Require neutrality of each whole application. A fixpoint can be stuck as a
   head but reduce once applied, so neutrality of the head alone is
   insufficient. *)
| cn_App : forall t t' a a' na A B s,
    typing Σ Γ (tProd na A B) (tSort s) ->
    Σ ;;; Γ ⊢ t ~A↓[Conv] t' ▹ tProd na A B ->
    Σ ;;; Γ ⊢ a ≤A↑[Conv] a' : A ->
    whne Σ Γ (tApp t a) -> whne Σ Γ (tApp t' a') ->
    Σ ;;; Γ ⊢ tApp t a ~A↑[pb] tApp t' a' ▹ B {0 := a}

(* Mirror the right predicate's typing, side conditions, branches, and
   scrutinee data so the rule can be rebuilt after swapping sides. The
   scrutinee premise ties the right indices to the right scrutinee. *)
| cn_Case : forall ci p p' ps c c' brs brs' typs indices indices' mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
    let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    (* A match is BLOCKED ON ITS SCRUTINEE only when the inductive is
       relevant: at an irrelevant one the weak-head machine either fires
       [wh_iota_irrel] or stops by [whne_tCase_irrel], neither of which looks
       at the scrutinee, so such a match never reaches this layer through a
       neutral scrutinee.  The premise mirrors [PCUICNormal.dn_whne_case] and
       is what [whne_tCase] asks for. *)
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p ps mdecl idecl ptm brs ->
    typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p' ps mdecl idecl indices' predctx' ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p' ps mdecl idecl ptm' brs' ->
    cumul_predicate (fun Γ t u A => Σ ;;; Γ ⊢ t ≤A↑[Conv] u : A)
      (compare_universe Σ Conv) Γ p p'
      (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)])) ps ->
    Σ ;;; Γ ⊢ c ~A↓[Conv] c' ▹ (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    Σ ;;; Γ ⊢ c' ~A↓[Conv] c ▹ (mkApps (tInd ci.(ci_ind) p'.(puinst)) (p'.(pparams) ++ indices')) ->
    cumul_branches (fun Γ t u A => Σ ;;; Γ ⊢ t ≤A↑[Conv] u : A) Γ p brs brs' typs ->
    Σ ;;; Γ ⊢ tCase ci p c brs ~A↑[pb] tCase ci p' c' brs' ▹ mkApps ptm (indices ++ [c])

| cn_Proj : forall p c c' u mdecl idecl cdecl pdecl args s,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = ind_npars mdecl ->
    (* The MIRROR premise, exactly as [cn_App] carries [type_App]'s
       [tProd na A B : tSort s].  [type_Proj] and [cumul_Proj] both sort the
       instantiated projection type, so this rule does too: the seven rules of
       [check_ne] carry exactly the premises of the matching rule of [typing],
       which is what makes [conv_ne_subject_typed] go through with nothing
       new. *)
    typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) (tSort s) ->
    Σ ;;; Γ ⊢ c ~A↓[Conv] c' ▹ mkApps (tInd p.(proj_ind) u) args ->
    Σ ;;; Γ ⊢ tProj p c ~A↑[pb] tProj p c' ▹ subst0 (c :: List.rev args) pdecl.(proj_type)@[u]

(* Fixpoints and cofixpoints are neutral heads in PCUIC: a stuck
   [mkApps (tFix mfix idx) args] is compared by [cn_App] down to a bare
   [tFix], so the congruence has to live here and not at the whnf layer. *)
| cn_Fix : forall mfix mfix' idx decl,
    nth_error mfix idx = Some decl ->
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
    wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤A↑[Conv] u : A) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tFix mfix idx ~A↑[pb] tFix mfix' idx ▹ decl.(dtype)

(** This neutral cofixpoint rule cannot supply a comparison with neutral
   subjects: a bare cofixpoint is a value. [cd_CoFix] provides the comparison
   at the weak-head layer. *)
| cn_CoFix : forall mfix mfix' idx decl,
    nth_error mfix idx = Some decl ->
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
    wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤A↑[Conv] u : A) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tCoFix mfix idx ~A↑[pb] tCoFix mfix' idx ▹ decl.(dtype)

(** ** check_ne_whnf: [check_ne] with the inferred type reduced to a whnf.
    logrel-mltt's [_⊢_~_↓_].  This is what [cn_App], [cn_Proj] and [cn_Case]
    consume, so that the head's inferred type is exposed before its pieces are
    read off. *)

with check_ne_whnf {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=

| cnw_red : forall t u A B s,
    Σ ;;; Γ ⊢ t ~A↑[Conv] u ▹ A ->
    typing Σ Γ A (tSort s) ->
    red_typed_check typing Σ Γ (tSort s) A B ->
    whnf Σ Γ B ->
    Σ ;;; Γ ⊢ t ~A↓[pb] u ▹ B

where " Σ ;;; Γ ⊢ t ≤A↑[ pb ] u : A" := (@check_conv _ _ Σ Γ pb t u A) : type_scope
and   " Σ ;;; Γ ⊢ t ≤A↓[ pb ] u : A" := (@check_whnf _ _ Σ Γ pb t u A) : type_scope
and   " Σ ;;; Γ ⊢ t ~A↑[ pb ] u ▹ A" := (@check_ne _ _ Σ Γ pb t u A) : type_scope
and   " Σ ;;; Γ ⊢ t ~A↓[ pb ] u ▹ A" := (@check_ne_whnf _ _ Σ Γ pb t u A) : type_scope.

Set Elimination Schemes.

(** [check_conv] is the algorithmic conversion; this is the name upstream's
    PCUICCumulativity.v uses, kept so the port is recognisable. *)
Definition cumulAlgo_gen `{checker_flags} typing Σ Γ pb := check_conv typing Σ Γ pb.
Definition convAlgo `{checker_flags} typing (Σ : global_env_ext) Γ := check_conv typing Σ Γ Conv.
Definition cumulAlgo `{checker_flags} typing (Σ : global_env_ext) Γ := check_conv typing Σ Γ Cumul.

(** The generated mutual eliminator generalizes the context and comparison
   mode and supplies hypotheses under nested premises. Its [All3_all]
   witnesses need adaptation before using helpers stated with [All3_dep]. *)

Scheme check_conv_rect := Induction for check_conv Sort Type
  with check_whnf_rect := Induction for check_whnf Sort Type
  with check_ne_rect := Induction for check_ne Sort Type
  with check_ne_whnf_rect := Induction for check_ne_whnf Sort Type.

Combined Scheme conv_mutrect
  from check_conv_rect, check_whnf_rect, check_ne_rect, check_ne_whnf_rect.

(** ** Instantiating the generic conversion plumbing

    [PCUICConversion] (from Common/EnvironmentTyping.v) is already stated over
    a TYPED [cumul_gen Σ Γ pb t u A] on this branch, since [cumulSpec0] is
    typed, so the declaration and context combinators are reusable verbatim. *)

Module PCUICConversionParAlgo <: EnvironmentTyping.ConversionParSig
  PCUICTerm PCUICEnvironment PCUICTermUtils PCUICEnvTyping.
  Definition cumul_gen := @cumulAlgo_gen.
End PCUICConversionParAlgo.

(* ========================================================================== *)
(** * Basic properties                                                        *)
(* ========================================================================== *)

(** The parametric notations cannot be used in lemma statements: the [typing]
    parameter occurs nowhere in the type of the relation, so it is not
    inferable.  These are the same notations at the concrete [typing]. *)
Notation " Σ ;;; Γ ⊢ t ≤A[ pb ] u : A " := (@check_conv _ typing Σ Γ pb t u A)
  (at level 50, Γ, t, u at next level) : type_scope.
Notation " Σ ;;; Γ ⊢ t ≤D[ pb ] u : A " := (@check_whnf _ typing Σ Γ pb t u A)
  (at level 50, Γ, t, u at next level) : type_scope.
Notation " Σ ;;; Γ ⊢ t ~N[ pb ] u ▹ A " := (@check_ne _ typing Σ Γ pb t u A)
  (at level 50, Γ, t, u at next level) : type_scope.
Notation " Σ ;;; Γ ⊢ t ~W[ pb ] u ▹ A " := (@check_ne_whnf _ typing Σ Γ pb t u A)
  (at level 50, Γ, t, u at next level) : type_scope.
Notation " Σ ;;; Γ ⊢ t ≤S[ pb ] u : A " := (@cumulSpec0 _ typing Σ Γ pb t u A)
  (at level 50, Γ, t, u at next level) : type_scope.

(* ========================================================================== *)
(** * Adapters for the nested premises                                        *)
(*                                                                            *)
(*  [conv_mutrect] hands the induction hypothesis for a nested [All3], [All2]  *)
(*  or [Alli] premise as the parametricity lifting [Scheme All] generates for  *)
(*  it, which is a second structure over the first rather than a hypothesis    *)
(*  per element.  These turn one into the other.                               *)
(* ========================================================================== *)

Lemma All3_all_impl {A B C} {R : A -> B -> C -> Type}
  {PR : forall a b c, R a b c -> Type} {Q : A -> B -> C -> Type}
  {l l' l''} {a : All3 R l l' l''} :
  All3_all A B C R PR l l' l'' a ->
  (forall x y z r, PR x y z r -> Q x y z) ->
  All3 Q l l' l''.
Proof. intros h H. induction h; constructor; eauto. Qed.

Lemma All2_all_impl {A B} {R : A -> B -> Type}
  {PR : forall a b, R a b -> Type} {Q : A -> B -> Type}
  {l l'} {a : All2 R l l'} :
  All2_all A B R PR l l' a ->
  (forall x y r, PR x y r -> Q x y) ->
  All2 Q l l'.
Proof. intros h H. induction h; constructor; eauto. Qed.

Lemma Alli_all_impl {A} {P : nat -> A -> Type}
  {PP : forall n a, P n a -> Type} {Q : nat -> A -> Type}
  {n l} {a : Alli P n l} :
  Alli_all A P PP n l a ->
  (forall i x r, PP i x r -> Q i x) ->
  Alli Q n l.
Proof. intros h H. induction h; constructor; eauto. Qed.

(** Reflexivity is a THEOREM of this system and not a rule, and no statement
    parametric in [typing] can give it: every rule of [check_whnf] constrains
    the SHAPE of the type or of the subject, so reflexivity has to case on a
    weak head normal form, and producing one needs normalisation of the
    concrete [typing].

    It is [AlgoReflStatement] of Conversion/PCUICConvStatements.v, at the
    concrete [typing] and under [NormalizationIn Σ]. *)

(** Both endpoints of a typed reduction sequence are typed, with no appeal to
    subject reduction: the witnesses are carried by the sequence itself. *)
Lemma red_typed_source {cf} tying Σ Γ A t u :
  red_typed_check tying Σ Γ A t u -> tying Σ Γ t A.
Proof. destruct 1; assumption. Qed.

Lemma red_typed_target {cf} tying Σ Γ A t u :
  red_typed_check tying Σ Γ A t u -> tying Σ Γ u A.
Proof. induction 1; assumption. Qed.

(** Chaining reduction into the checking layer. *)
Lemma red_typed_trans {cf} tying Σ Γ A t v u :
  red_typed_check tying Σ Γ A t v -> red_typed_check tying Σ Γ A v u -> red_typed_check tying Σ Γ A t u.
Proof.
  induction 1 as [t ht|t v w ht r _ IH]; [trivial|].
  intro h. econstructor; [eassumption|eassumption|]. now apply IH.
Qed.

(* ========================================================================== *)
(** * Statements left open                                                    *)
(*                                                                            *)
(*  Stated precisely here and proved elsewhere or not at all.  These are the  *)
(*  obligations the design generates, in dependency order; each note says      *)
(*  where its statement stands.                                               *)
(* ========================================================================== *)

Section OpenStatements.
  Context {cf : checker_flags}.

  (** (O1) Subject reduction, in the form needed to recover upstream's bridge
      lemmas ([red_cumul], [red_conv], ...) from [red_typed_check].  Not available
      on this branch: PCUICSR.v is not in pcuic/_RocqProject.in. *)
  Definition SubjectReductionStatement :=
    forall (Σ : global_env_ext) Γ t u A,
      wf Σ -> Σ ;;; Γ |- t : A -> red1 Σ Γ t u -> Σ ;;; Γ |- u : A.

  (** (O2) One STRATEGY step is a conversion in the declarative system: the
      workhorse of the easy direction.  Not free: every [whred1] rule has a
      matching [cumulSpec0] rule, but the [cumulSpec0] one carries typing
      premises that [whred1] does not, and concludes at the natural type of the
      redex rather than at an arbitrary [A].

      Stated at [whred1] rather than at [red1], which is what [red_typed_check] now
      carries.  That is strictly easier: [whred1] has no congruence under a
      binder and none inside a fixpoint's definitions, so the four cases
      ([fix_red_ty], [fix_red_body], [cofix_red_ty], [cofix_red_body]) that
      needed subject reduction simply do not arise. *)
  Definition Whred1CumulSpecAtStatement (Σ : global_env_ext) : Type :=
    forall Γ t u A,
      Σ ;;; Γ |- t : A -> whred1 Σ Γ t u ->
      Σ ;;; Γ ⊢ t ≤S[Conv] u : A.

  (** The environment-quantified form, which is what (O2)'s consumers take. *)
  Definition Whred1CumulSpecStatement :=
    forall Σ : global_env_ext, wf Σ -> Whred1CumulSpecAtStatement Σ.

  (** (O3) The easy direction, over all four judgements simultaneously.  By
      [conv_mutrect], using (O2) and [cumul_Trans] for [cc_red] and [cnw_red],
      and a congruence-for-congruence mapping elsewhere, except at
      [cd_eta_record] where (O10) is needed. *)
  Definition AlgoImpliesSpecStatement :=
    forall (Σ : global_env_ext) Γ pb t u A,
      wf Σ -> wf_local Σ Γ ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
      Σ ;;; Γ ⊢ t ≤S[pb] u : A.

  Definition NeutralImpliesSpecStatement :=
    forall (Σ : global_env_ext) Γ t u A,
      wf Σ -> wf_local Σ Γ ->
      Σ ;;; Γ ⊢ t ~N[Conv] u ▹ A ->
      Σ ;;; Γ ⊢ t ≤S[Conv] u : A.

  (** Type conversion is an admissibility property. Comparing the types
     algorithmically exposes their shapes and components;
     the removed legacy type-conversion module proved the property under its
     section hypotheses. *)
  Definition AlgoTypeConversionStatement :=
    forall (Σ : global_env_ext) Γ pb t u A B s,
      wf Σ ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
      Σ ;;; Γ |- B : tSort s ->
      Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : B.

  (** Checking symmetry preserves the expected type. Neutral symmetry returns
     a new inferred type because dependent result types mention the left
     subject. *)
  Definition ConvCheckSymStatement :=
    forall (Σ : global_env_ext) Γ t u A,
      wf Σ ->
      Σ ;;; Γ ⊢ t ≤A[Conv] u : A ->
      Σ ;;; Γ ⊢ u ≤A[Conv] t : A.

  Definition ConvNeSymStatement :=
    forall (Σ : global_env_ext) Γ t u A,
      wf Σ ->
      Σ ;;; Γ ⊢ t ~N[Conv] u ▹ A ->
      ∑ B s, (Σ ;;; Γ ⊢ u ~N[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s).
  (* Neutral symmetry returns an algorithmic comparison of inferred types.
     Inverting that comparison recovers the product shape needed by
     application, together with its component comparisons. *)
  Definition ConvImpliesCumulStatement :=
    forall (Σ : global_env_ext) Γ t u A,
      Σ ;;; Γ ⊢ t ≤A[Conv] u : A -> Σ ;;; Γ ⊢ t ≤A[Cumul] u : A.

  (** Typed comparison contains syntactic equality on well-typed terms. Eta
     and proof irrelevance also relate terms with different syntax. *)
  Definition UntypedImpliesTypedStatement :=
    forall (Σ : global_env_ext) Γ pb t u A,
      wf Σ -> Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
      compare_term Σ Σ Conv t u ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A.

  (** (O8) The hard direction.  Needs transitivity of the algorithmic
      relation, hence confluence of [red1], hence (via Newman) local
      confluence plus a normalization assumption.  Also needs (O4) for
      [cumul_Cumul] and (O5) for [cumul_Sym].  Explicitly out of scope. *)
  Definition SpecImpliesAlgoStatement :=
    forall (Σ : global_env_ext) Γ pb t u A,
      wf Σ -> wf_local Σ Γ ->
      Σ ;;; Γ ⊢ t ≤S[pb] u : A ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A.

  (** (O9) The coincidence theorem, the point of the exercise. *)
  Definition CoincidenceStatement :=
    forall (Σ : global_env_ext) Γ pb t u A,
      wf Σ -> wf_local Σ Γ ->
      (Σ ;;; Γ ⊢ t ≤A[pb] u : A) <~> (Σ ;;; Γ ⊢ t ≤S[pb] u : A).

  (** Soundness of pairwise record eta: projection comparisons imply
     declarative conversion of the reconstructed records. Completeness needs
     the converse direction. *)
  Definition EtaRecordPairwiseStatement :=
    forall (Σ : global_env_ext) Γ pb t u p mdecl idecl cdecl pdecl univ args,
      wf Σ -> wf_local Σ Γ ->
      declared_projection Σ p mdecl idecl cdecl pdecl ->
      let ind := p.(proj_ind) in
      let nargs := mdecl.(ind_npars) in
      #|args| = nargs ->
      Σ ;;; Γ |- t : mkApps (tInd ind univ) args ->
      Σ ;;; Γ |- u : mkApps (tInd ind univ) args ->
      Alli (fun i pd =>
              Σ ;;; Γ ⊢ tProj (mkProjection ind nargs i) t
                   ≤S[Conv] tProj (mkProjection ind nargs i) u
                   : subst0 (t :: List.rev args) pd.(proj_type)@[univ])
           0 idecl.(ind_projs) ->
      Σ ;;; Γ ⊢ t ≤S[pb] u : mkApps (tInd ind univ) args.

  (** Typed progress supplies a weak-head form or a step. Completeness needs
     it to construct [cc_red]; uniqueness of existing normal forms is a
     separate property. *)
  Definition WhnfProgressStatement :=
    forall (Σ : global_env_ext) Γ t A,
      wf Σ -> Σ ;;; Γ |- t : A ->
      whnf Σ Γ t + (∑ v, whred1 Σ Γ t v).

  (** Neutral type uniqueness relates the inferred and expected types of a
     neutral subject. Soundness uses this typing property to reindex neutral
     comparison at the expected type. *)
  Definition NeTypeEqStatement :=
    forall (Σ : global_env_ext) Γ t A B,
      wf Σ -> whne Σ Γ t ->
      Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t : B ->
      ∑ s, Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s.

  (** The consequence, [cd_ne]'s obligation.  The comparison of the two types
      is asked at [Conv] because that is the side [cumul_Cumul] consumes; the
      statement above is universally quantified in [A] and [B], so instantiating
      it both ways gives the equality when it is wanted. *)
  Definition ConvTypeIndependenceStatement :=
    forall (Σ : global_env_ext) Γ t u M A,
      wf Σ -> whne Σ Γ t ->
      Σ ;;; Γ ⊢ t ≤S[Conv] u : M ->
      Σ ;;; Γ |- t : A ->
      Σ ;;; Γ ⊢ t ≤S[Conv] u : A.

  (** Context transport requires decorated context conversion and a
     well-formed target to move typing premises. Equal stored bodies preserve
     unfolding and neutrality of variables. *)
  Definition ContextConversionStatement :=
    forall (Σ : global_env_ext) Γ Δ pb t u A,
      wf Σ ->
      cumul_ctx Σ Δ Γ ->
      wf_local Σ Δ ->
      ctx_bodies_eq Δ Γ ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
      Σ ;;; Δ ⊢ t ≤A[pb] u : A.

  (** Absorb a typed reduction prefix into [cc_red]. First use reduction
     soundness to reindex its typing witnesses at the weak-head form of the
     expected type. *)
  Definition ConvCheckRedLStatement :=
    forall (Σ : global_env_ext) Γ pb t v u A,
      wf Σ ->
      red_typed_check typing Σ Γ A t v ->
      Σ ;;; Γ ⊢ v ≤A[pb] u : A ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A.

End OpenStatements.

(* The upstream port inventory and design history are archived in
   [proof-commentary-legacy.md]. *)
