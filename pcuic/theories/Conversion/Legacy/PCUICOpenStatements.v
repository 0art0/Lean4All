(* Distributed under the terms of the MIT license. *)
(** Named dependencies of the legacy conversion metatheory. These
   [Type]-valued statements become explicit parameters of conditional
   theorems. Some have downstream proofs; consult their definitions and
   consumers for the current assumption boundary. Longer notes:
   [proof-commentary-legacy.md#pcuicopenstatements]. *)

From Stdlib Require Import ssreflect.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICSubslet PCUICWfUniverses PCUICCumulTyping PCUICValidity
     PCUICValidityProj
     PCUICNormalLegacy PCUICSortRelevance PCUICGlobalEnv
     PCUICAlgoConv PCUICAlgoConvProps PCUICAlgoConvCtx PCUICWhnfProgress.

Implicit Types (cf : checker_flags).
Local Open Scope type_scope.

(* Checking-layer soundness, exposed separately for consumers that do not
   need the full mutual theorem. [PCUICSoundnessOf.algo_impl_spec_check_of]
   supplies this statement. *)
Definition AlgoImpliesSpecCheckStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u A,
    Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.

(** Weak-head comparison soundness, supplied by
   [PCUICSoundnessOf.algo_impl_spec_whnf_of] as a projection of the mutual
   soundness theorem. *)
Definition AlgoImpliesSpecWhnfStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u A,
    Σ ;;; Γ ⊢ t ≤D[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.

(** Algorithmic type conversion at a fixed environment, supplied by
   [PCUICAlgoConvType.conv_type_conv]. *)
Definition AlgoTypeConversionAtStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u A B s,
    Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ |- B : tSort s ->
    Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s -> Σ ;;; Γ ⊢ t ≤A[pb] u : B.

(** Typed weak-head normalization in the form consumed by [cc_red].
   [PCUICNoBlock.red_typed_to_whnf_whnf] supplies it from normalization and
   progress dependencies. *)
Definition WhnfOfStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ A t,
    Σ ;;; Γ |- t : A -> ∑ u, red_typed typing Σ Γ A t u × whnf Σ Γ u.

(** Both subjects of declarative conversion are typed at its index.
   [PCUICCumulTyping.cumulSpec0_typing] proves this from [cumul_typing_gaps]. *)
Definition SpecTypedStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u A,
    Σ ;;; Γ ⊢ t ≤S[pb] u : A ->
    (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).

(** Sorting validity, supplied by [PCUICValidityFull.validity_sort_full]. *)
Definition ValidSortStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ t T, Σ ;;; Γ |- t : T -> ∑ s, Σ ;;; Γ |- T : tSort s.

(** Checking-layer symmetry, proved in [PCUICAlgoConvSym]. Factored fixpoint
   proofs consume the induction data directly; downstream wrappers can use
   this assembled statement. *)
Definition ConvCheckSymAtStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ t u A,
    Σ ;;; Γ ⊢ t ≤A[Conv] u : A -> Σ ;;; Γ ⊢ u ≤A[Conv] t : A.

(** Weak-head transitivity, supplied by [PCUICAlgoConvTrans.conv_whnf_trans]
   under its section dependencies. *)
Definition ConvWhnfTransStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u v A,
    whnf Σ Γ A -> whnf Σ Γ t -> whnf Σ Γ u -> whnf Σ Γ v ->
    Σ ;;; Γ ⊢ t ≤D[pb] u : A -> Σ ;;; Γ ⊢ u ≤D[pb] v : A ->
    Σ ;;; Γ ⊢ t ≤D[pb] v : A.

(** Classification of weak-head normal types. [PCUICWhnfTypeShape] derives it
   by excluding the non-type shapes using product-chain and
   inductive-telescope no-confusion. *)
Definition WhnfTypeShapeStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ A s,
    whnf Σ Γ A -> Σ ;;; Γ |- A : tSort s ->
    ((∑ s0, A = tSort s0) + (∑ na A0 B0, A = tProd na A0 B0))
    + ((∑ i univ args, A = mkApps (tInd i univ) args) + whne Σ Γ A).

(** Exclude a bare cofixpoint from inhabiting a sort. Its declared type is an
   inductive telescope up to a conversion chain, so [PCUICRecordEta] derives
   this from [arity_reach_not_sort]. *)
Definition CoFixTyStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ mfix idx S,
    Σ ;;; Γ |- tCoFix mfix idx : tSort S -> False.

(** Checking reflexivity specialized to types. [PCUICAlgoConvSym.algo_refl]
   supplies this interface for downstream audit lemmas. *)
Definition ReflTyStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ A s,
    Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ ⊢ A ≤A[Conv] A : tSort s.

(** Eta-expand neutral comparisons at product types.
   [PCUICAlgoConvEta.neutral_at_prod] uses a normalization-based measure
   because each expansion adds an application to the subjects. *)
Definition NeutralAtProdStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u na A0 B0 M,
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ |- t : tProd na A0 B0 ->
    Σ ;;; Γ |- u : tProd na A0 B0 ->
    Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ t ≤D[pb] u : tProd na A0 B0.

(** Exclude constructor spines from sort types using
   [PCUICRecordEta.no_constructor_at_sort_from_reach]. *)
Definition NoCtorAtSortStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ i k u args S,
    Σ ;;; Γ |- mkApps (tConstruct i k u) args : tSort S -> False.

(* Checking reflexivity requires normalization followed by recursive
   comparison of the resulting forms. Structural recursion on the original
   subject does not cover those recursive calls. *)
Definition AlgoReflStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ t A, Σ ;;; Γ |- t : A -> Σ ;;; Γ ⊢ t ≤A[Conv] t : A.

(** The NEUTRAL half of the same mutual induction.  The inferred type is
    EXISTENTIAL, because the neutral judgement computes it rather than
    receiving it, and the caller relates it to whatever type it has in hand
    by (O14).

    Not assumed anywhere.  It is taken as an explicit parameter by the
    [cn_App], [cn_Case] and [cn_Proj] branch lemmas of
    Conversion/Legacy/PCUICAlgoConvComplete.v, which is what makes those branches
    exhibitable before the mutual induction that discharges both halves at
    once is written.  It is named here rather than written out at each of
    those lemmas so that the three cannot drift apart. *)
Definition AlgoReflNeStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ t A, whne Σ Γ t -> Σ ;;; Γ |- t : A ->
    ∑ B, Σ ;;; Γ ⊢ t ~N[Conv] t ▹ B.

(** Substitute convertible definition bodies into a comparison under a [vdef]
   binder. Substitution can create redexes, so this needs normalization
   rather than a direct replay of weak-head comparison rules. *)
Definition ConvCheckSubstLetStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ na t t' ty codom u u',
    Σ ;;; Γ |- t : ty -> Σ ;;; Γ |- t' : ty ->
    Σ ;;; Γ ,, vdef na t ty |- u : codom ->
    Σ ;;; Γ ,, vdef na t ty |- u' : codom ->
    Σ ;;; Γ ⊢ t ≤A[Conv] t' : ty ->
    Σ ;;; Γ ,, vdef na t ty ⊢ u ≤A[Conv] u' : codom ->
    Σ ;;; Γ ⊢ u {0 := t} ≤A[Conv] u' {0 := t'} : codom {0 := t}.

(** Compare two instances of a transparent constant body. This is algorithmic
   universe-instance congruence; the declaration and consistency premises fix
   the body, its type, and both instances. *)
Definition ConstBodyInstanceStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ c decl u u' body,
    declared_constant Σ c decl ->
    decl.(cst_body) = Some body ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    consistent_instance_ext Σ decl.(cst_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    Σ ;;; Γ |- tConst c u : decl.(cst_type)@[u] ->
    Σ ;;; Γ ⊢ body@[u] ≤A[Conv] body@[u'] : decl.(cst_type)@[u].

(** The converse of record-eta soundness: recover comparisons of projections
   from a comparison of reconstructed records. Normalization witnesses
   connect those comparisons to the original subjects. *)
Definition EtaRecordConverseStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ t u t' u' p mdecl idecl cdecl pdecl univ args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    Σ ;;; Γ |- t : mkApps (tInd p.(proj_ind) univ) args ->
    Σ ;;; Γ |- u : mkApps (tInd p.(proj_ind) univ) args ->
    red_typed typing Σ Γ (mkApps (tInd p.(proj_ind) univ) args) t t' ->
    whnf Σ Γ t' ->
    red_typed typing Σ Γ (mkApps (tInd p.(proj_ind) univ) args) u u' ->
    whnf Σ Γ u' ->
    Σ ;;; Γ ⊢ mkApps (tConstruct p.(proj_ind) 0 univ)
                (args ++ mapi (fun i _ =>
                   tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t)
                   idecl.(ind_projs))
         ≤A[Conv] mkApps (tConstruct p.(proj_ind) 0 univ)
                (args ++ mapi (fun i _ =>
                   tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u)
                   idecl.(ind_projs))
         : mkApps (tInd p.(proj_ind) univ) args ->
    (#|args| = mdecl.(ind_npars))
    × Alli (fun i pd =>
              Σ ;;; Γ ⊢ tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t'
                   ≤A[Conv] tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u'
                   : subst0 (t' :: List.rev args) pd.(proj_type)@[univ])
           0 idecl.(ind_projs).

(** Recover the inductive head and spine length of a neutral comparison's
   inferred type, together with its typing. The inferred type may differ
   syntactically from the expected inductive application. *)
Definition NeutralIndTypeStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ t u i univ args M,
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ |- t : mkApps (tInd i univ) args ->
    Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
    ∑ univ' args',
      (M = mkApps (tInd i univ') args') × (#|args'| = #|args|)
      × (Σ ;;; Γ |- t : M).

(** Require projection result types of irrelevant records to be irrelevant.
   This is a property of the declaration and permitted eliminations, used by
   the proof-irrelevance case of projection completeness. *)
Definition ProjIrrelevantStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ p mdecl idecl cdecl pdecl u args c,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = ind_npars mdecl ->
    Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
    is_irrelevant typing Σ Γ (mkApps (tInd p.(proj_ind) u) args) ->
    is_irrelevant typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]).

(** Relate projection result types before and after weak-head reduction of the
   scrutinee. The reduction premise connects the two substituted types and
   justifies reindexing. *)
Definition ProjTypeRedStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ p mdecl idecl cdecl pdecl u args c cn s,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = ind_npars mdecl ->
    Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
    red_typed typing Σ Γ (mkApps (tInd p.(proj_ind) u) args) c cn ->
    Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s ->
    Σ ;;; Γ ⊢ subst0 (cn :: List.rev args) pdecl.(proj_type)@[u]
         ≤A[Conv] subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s.

(** Compare projection reducts at the projection's result type. Constructor
   projections require field typing from the telescope; cofixpoint
   projections additionally expose an unfolding. *)
Definition ProjStepStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ p mdecl idecl cdecl pdecl u args cn cn' arg arg',
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = ind_npars mdecl ->
    whnf Σ Γ cn -> whnf Σ Γ cn' ->
    Σ ;;; Γ |- cn : mkApps (tInd p.(proj_ind) u) args ->
    Σ ;;; Γ |- cn' : mkApps (tInd p.(proj_ind) u) args ->
    Σ ;;; Γ ⊢ cn ≤D[Conv] cn' : mkApps (tInd p.(proj_ind) u) args ->
    Σ ;;; Γ |- tProj p cn ⇝w arg -> Σ ;;; Γ |- tProj p cn' ⇝w arg' ->
    Σ ;;; Γ ⊢ arg ≤A[Conv] arg'
         : subst0 (cn :: List.rev args) pdecl.(proj_type)@[u].

(** Compare case reducts at the case's result type. Iota requires substitution
   into the branch context; cofixpoint unfolding produces another case
   comparison. *)
Definition CaseStepStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ ci p p' pty ps c cn cn' brs brs' typs indices mdecl idecl v v',
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl
                         idecl indices predctx ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       ptm brs ->
    cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
                    (compare_universe Σ Conv) Γ p p' pty ps ->
    cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ p brs brs'
                   typs ->
    whnf Σ Γ cn -> whnf Σ Γ cn' ->
    Σ ;;; Γ |- cn : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ |- cn' : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ ⊢ cn ≤D[Conv] cn'
         : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ |- tCase ci p cn brs : mkApps ptm (indices ++ [c]) ->
    Σ ;;; Γ |- tCase ci p' cn' brs' : mkApps ptm (indices ++ [c]) ->
    Σ ;;; Γ |- tCase ci p cn brs ⇝w v ->
    Σ ;;; Γ |- tCase ci p' cn' brs' ⇝w v' ->
    Σ ;;; Γ ⊢ v ≤A[Conv] v' : mkApps ptm (indices ++ [c]).

(** Handle a case comparison where one side is normal and the other reduces.
   The premises restrict this mixed behavior to proof irrelevance and record
   eta. *)
Definition CaseMixedStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb ci p p' pty ps c cn cn' brs brs' typs indices mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl
                         idecl indices predctx ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       ptm brs ->
    cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
                    (compare_universe Σ Conv) Γ p p' pty ps ->
    cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ p brs brs'
                   typs ->
    whnf Σ Γ cn -> whnf Σ Γ cn' ->
    Σ ;;; Γ |- cn : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ |- cn' : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ ⊢ cn ≤D[Conv] cn'
         : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    ((whne Σ Γ cn × (whne Σ Γ cn' -> False))
     + ((whne Σ Γ cn -> False) × whne Σ Γ cn')) ->
    (is_irrelevant typing Σ Γ
       (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices))
     + (∑ pr mdecl0 idecl0 cdecl0 pdecl0,
          declared_projection Σ pr mdecl0 idecl0 cdecl0 pdecl0
          × (pr.(proj_ind) = ci.(ci_ind)))) ->
    Σ ;;; Γ |- tCase ci p cn brs : mkApps ptm (indices ++ [c]) ->
    Σ ;;; Γ |- tCase ci p' cn' brs' : mkApps ptm (indices ++ [c]) ->
    Σ ;;; Γ ⊢ tCase ci p cn brs ≤A[pb] tCase ci p' cn' brs'
         : mkApps ptm (indices ++ [c]).

(** Completeness restricted to types compared at a sort. Type-reindexing
   clients use this statement without assuming completeness at arbitrary term
   types. *)
Definition SpecImpliesAlgoTypeStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb A B s,
    wf_local Σ Γ -> Σ ;;; Γ ⊢ A ≤S[pb] B : tSort s ->
    Σ ;;; Γ ⊢ A ≤A[pb] B : tSort s.

(** [REDUCTION]. Consumed by AlgoConvSubst (hO8). *)
(** (O8) at one environment, unrestricted. *)
Definition SpecImpliesAlgoAtStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u A,
    wf_local Σ Γ -> Σ ;;; Γ ⊢ t ≤S[pb] u : A -> Σ ;;; Γ ⊢ t ≤A[pb] u : A.

(** ** And in general, modulo COMPLETENESS

    The congruence is already proved for the SPECIFICATION, in the empty
    context and at the constant's own universes, by
    [typing_univ_instance_congr_decl] of Typing/PCUICUnivInstanceCongr.v.  The
    constant's type is closed, so weakening the algorithmic comparison from
    the empty context to [Γ] is [weakening_conv_check_0] of
    Conversion/Legacy/PCUICAlgoConvRename.v followed by [lift_closed].  What is left
    between the two is the CONVERSE of (O3), completeness of the checking
    layer at a type comparison.  It is not symmetry, and it is not a
    consequence of anything assumed in Conversion/Legacy/PCUICAlgoConvSym.v, so this
    settles the shape of the debt [hConstSym] really carries. *)
(** [REDUCTION]. Consumed by PCUICSymAudit (hCompleteA). *)
(** Completeness of the checking layer at a type comparison. *)
Definition CompleteAStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ A B s,
    Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s -> Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s.

(** After swapping cofixpoint blocks, compose the reversed declared-type
   comparison with the original reindexing to the expected type. *)
Definition CoFixSymReindexStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ mfix mfix' idx decl d' A s sx,
    nth_error mfix idx = Some decl ->
    nth_error mfix' idx = Some d' ->
    wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
    Σ ;;; Γ ⊢ d'.(dtype) ≤A[Conv] decl.(dtype) : tSort sx ->
    Σ ;;; Γ ⊢ decl.(dtype) ≤A[Conv] A : tSort s ->
    Σ ;;; Γ ⊢ d'.(dtype) ≤A[Conv] A : tSort s.

(** Compare the result types inferred by the two orientations of [cn_Proj].
   [declared_projection] ties the substituted body to its declaration and
   prevents an unconstrained, possibly ill-scoped type. *)
Definition SymProjTyStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ (i : inductive) mdecl idecl cdecl pdecl
    (pr : projection) univ univ' args args' c c' T S,
    declared_projection Σ pr mdecl idecl cdecl pdecl ->
    pr.(proj_ind) = i ->
    #|args| = mdecl.(ind_npars) ->
    #|args'| = mdecl.(ind_npars) ->
    Σ ;;; Γ ⊢ c ~W[Conv] c' ▹ T ->
    Σ ;;; Γ ⊢ mkApps (tInd i univ) args
         ≤A[Conv] mkApps (tInd i univ') args' : tSort S ->
    ∑ s', (Σ ;;; Γ |- subst0 (c' :: List.rev args') pdecl.(proj_type)@[univ']
                 : tSort s')
          × (Σ ;;; Γ ⊢ subst0 (c :: List.rev args) pdecl.(proj_type)@[univ]
               ≤A[Conv] subst0 (c' :: List.rev args') pdecl.(proj_type)@[univ']
               : tSort s').

(** Constant symmetry must compare the declared type at two universe
   instances. [PCUICSymAudit] separates this universe congruence from the
   direct swap of the neutral rule. *)
Definition ConstSymStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb c u u' A,
    Σ ;;; Γ ⊢ tConst c u ~N[pb] tConst c u' ▹ A ->
    ∑ B s, (Σ ;;; Γ ⊢ tConst c u' ~N[Conv] tConst c u ▹ B)
           × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s).

(** Case symmetry uses the swapped predicate, scrutinee, and branch induction
   hypotheses. The remaining obligations compare inferred result types and
   transport predicate and branch contexts. *)
Definition CaseTyStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ pb ci p p' c c' brs brs' (indices indices' : list term)
    mdecl idecl,
    Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs'
         ▹ mkApps (it_mkLambda_or_LetIn
                     (case_predicate_context ci.(ci_ind) mdecl idecl p)
                     p.(preturn))
                  (indices ++ [c]) ->
    ∑ s, Σ ;;; Γ
           ⊢ mkApps (it_mkLambda_or_LetIn
                       (case_predicate_context ci.(ci_ind) mdecl idecl p)
                       p.(preturn))
                    (indices ++ [c])
           ≤A[Conv] mkApps (it_mkLambda_or_LetIn
                       (case_predicate_context ci.(ci_ind) mdecl idecl p')
                       p'.(preturn))
                    (indices' ++ [c'])
           : tSort s.

(** [REDUCTION]. Consumed by AlgoConvSym (hCaseCtx). *)
(** The second [cn_Case] residue of (O5), the two context moves. *)
Definition CaseCtxStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ pb ci p p' c c' brs brs' (typs indices : list term)
    mdecl idecl,
    Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs'
         ▹ mkApps (it_mkLambda_or_LetIn
                     (case_predicate_context ci.(ci_ind) mdecl idecl p)
                     p.(preturn))
                  (indices ++ [c]) ->
    @ctx_change cf Σ (Γ ,,, inst_case_predicate_context p')
                     (Γ ,,, inst_case_predicate_context p)
    × All3 (fun br br' (_ : term) =>
              @ctx_change cf Σ (Γ ,,, inst_case_branch_context p' br')
                               (Γ ,,, inst_case_branch_context p br))
           brs brs' typs.

(** Reverse a telescope-guided spine comparison using the per-argument swapped
   comparisons. Both the head's universe instance and the substituted
   codomains change, so the resulting type is existential. *)
Definition IndSpineSwapStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ (i : inductive) mdecl idecl u u' args args' s S
    (sp : conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤A[Conv] v : A)
            (typing Σ) Γ (idecl.(ind_type)@[u]) args args' (tSort s)),
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine_all _ (fun Δ t v A (_ : Σ ;;; Δ ⊢ t ≤A[Conv] v : A) =>
                        Σ ;;; Δ ⊢ v ≤A[Conv] t : A)
      (typing Σ) (fun _ _ _ _ => unit)
      Γ (idecl.(ind_type)@[u]) args args' (tSort s) sp ->
    wf_sort Σ s -> wf_sort Σ S -> compare_sort Σ Conv s S ->
    ∑ s', (conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤A[Conv] v : A)
             (typing Σ) Γ (idecl.(ind_type)@[u']) args' args (tSort s'))
          × wf_sort Σ s' × compare_sort Σ Conv s' S.

(** [REDUCTION]. Consumed by AlgoConvSym (hCtorSpineSwap). *)
(** Reading [cd_Construct]'s spine backwards. *)
Definition CtorSpineSwapStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ (i : inductive) k mdecl idecl cdecl u u'
    args args' T A s
    (sp : conv_spine (fun Δ t v A0 => Σ ;;; Δ ⊢ t ≤A[Conv] v : A0)
            (typing Σ) Γ (type_of_constructor mdecl cdecl (i, k) u)
            args args' T),
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine_all _ (fun Δ t v A0 (_ : Σ ;;; Δ ⊢ t ≤A[Conv] v : A0) =>
                        Σ ;;; Δ ⊢ v ≤A[Conv] t : A0)
      (typing Σ) (fun _ _ _ _ => unit)
      Γ (type_of_constructor mdecl cdecl (i, k) u) args args' T sp ->
    Σ ;;; Γ |- A : tSort s ->
    Σ ;;; Γ ⊢ T ≤A[Conv] A : tSort s ->
    ∑ T', (conv_spine (fun Δ t v A0 => Σ ;;; Δ ⊢ t ≤A[Conv] v : A0)
             (typing Σ) Γ (type_of_constructor mdecl cdecl (i, k) u')
             args' args T')
          × (Σ ;;; Γ ⊢ T' ≤A[Conv] A : tSort s).

(** Product transitivity aligns the right comparison's sorts and codomain
   context with the left comparison. The two derivations supply the required
   typings of the middle domain and codomain. *)
Definition ProdTransStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb na na' na'' a a' a'' b b' b'' S,
    Σ ;;; Γ ⊢ tProd na a b ≤D[pb] tProd na' a' b' : tSort S ->
    Σ ;;; Γ ⊢ tProd na' a' b' ≤D[pb] tProd na'' a'' b'' : tSort S ->
    Σ ;;; Γ ⊢ tProd na a b ≤D[pb] tProd na'' a'' b'' : tSort S.

(** Compose spine comparisons after aligning their universe instances and
   substituted intermediate domains. The per-argument induction hypotheses
   are supplied as data in [conv_spine_all]. *)
Definition IndSpineTransStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ (i : inductive) mdecl idecl u u' u''
    args args' args'' s s'
    (sp : conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C)
            (typing Σ) Γ (idecl.(ind_type)@[u]) args args' (tSort s)),
    declared_inductive Σ i mdecl idecl ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    cmp_universe_instance (compare_universe Σ Conv) u' u'' ->
    conv_spine_all _
      (fun Δ x y C (_ : Σ ;;; Δ ⊢ x ≤A[Conv] y : C) => forall z,
         Σ ;;; Δ ⊢ y ≤A[Conv] z : C -> Σ ;;; Δ ⊢ x ≤A[Conv] z : C)
      (typing Σ) (fun _ _ _ _ => unit)
      Γ (idecl.(ind_type)@[u]) args args' (tSort s) sp ->
    conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
      Γ (idecl.(ind_type)@[u']) args' args'' (tSort s') ->
    conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
      Γ (idecl.(ind_type)@[u]) args args'' (tSort s).

(** [REDUCTION]. Consumed by AlgoConvTrans (hCtorSpineTrans). *)
(** [cd_Construct] against [cd_Construct]. *)
Definition CtorSpineTransStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ (i : inductive) k mdecl idecl cdecl
    u u' u'' args args' args'' T T'
    (sp : conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C)
            (typing Σ) Γ (type_of_constructor mdecl cdecl (i, k) u)
            args args' T),
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    cmp_universe_instance (compare_universe Σ Conv) u' u'' ->
    conv_spine_all _
      (fun Δ x y C (_ : Σ ;;; Δ ⊢ x ≤A[Conv] y : C) => forall z,
         Σ ;;; Δ ⊢ y ≤A[Conv] z : C -> Σ ;;; Δ ⊢ x ≤A[Conv] z : C)
      (typing Σ) (fun _ _ _ _ => unit)
      Γ (type_of_constructor mdecl cdecl (i, k) u) args args' T sp ->
    conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
      Γ (type_of_constructor mdecl cdecl (i, k) u') args' args'' T' ->
    conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
      Γ (type_of_constructor mdecl cdecl (i, k) u) args args'' T.

(** Transitivity for eta comparisons with a constructor spine in the middle.
   Partially applied constructors can have product types, so the function-eta
   overlap must be handled. *)
Definition ConstructMidStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t v A i k univ args,
    Σ ;;; Γ ⊢ t ≤D[pb] mkApps (tConstruct i k univ) args : A ->
    Σ ;;; Γ ⊢ mkApps (tConstruct i k univ) args ≤D[pb] v : A ->
    Σ ;;; Γ ⊢ t ≤D[pb] v : A.

(** Transitivity for eta comparisons with a bare cofixpoint in the middle. The
   unrestricted expected type permits both function and record eta overlaps. *)
Definition CoFixMidStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t v A mfix idx,
    Σ ;;; Γ ⊢ t ≤D[pb] tCoFix mfix idx : A ->
    Σ ;;; Γ ⊢ tCoFix mfix idx ≤D[pb] v : A ->
    Σ ;;; Γ ⊢ t ≤D[pb] v : A.

(** Move the right record-eta projection comparisons to the type indices used
   by the left derivation. Its induction hypotheses can then compose them;
   declaration premises fix the projection bodies. *)
Definition EtaProjsMoveStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u v p mdecl idecl cdecl pdecl univ args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = ind_npars mdecl ->
    Σ ;;; Γ |- t : mkApps (tInd (proj_ind p) univ) args ->
    Σ ;;; Γ ⊢ t ≤D[pb] u : mkApps (tInd (proj_ind p) univ) args ->
    Σ ;;; Γ ⊢ u ≤D[pb] v : mkApps (tInd (proj_ind p) univ) args ->
    Alli (fun n pd =>
            Σ ;;; Γ ⊢ tProj (mkProjection (proj_ind p) (ind_npars mdecl) n) u
                 ≤A[Conv] tProj (mkProjection (proj_ind p) (ind_npars mdecl) n) v
                 : subst0 (t :: List.rev args) (proj_type pd)@[univ])
         0 (ind_projs idecl).

(** Compose neutral comparison at a record type with record eta. The neutral
   induction hypothesis alone does not provide comparisons of the subjects'
   projections. *)
Definition NeEtaRecordStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u v i univ args M,
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
    Σ ;;; Γ |- t : mkApps (tInd i univ) args ->
    Σ ;;; Γ |- u : mkApps (tInd i univ) args ->
    Σ ;;; Γ ⊢ u ≤D[pb] v : mkApps (tInd i univ) args ->
    Σ ;;; Γ ⊢ t ≤D[pb] v : mkApps (tInd i univ) args.

(** Align argument comparisons when composing two neutral applications. The
   inferred product types belong to the same middle head, which connects
   their domains through neutral type uniqueness. *)
Definition AppArgStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ t t' t'' a' a'' na A B na1 A1 B1,
    Σ ;;; Γ ⊢ t ~W[Conv] t' ▹ tProd na A B ->
    Σ ;;; Γ ⊢ t' ~W[Conv] t'' ▹ tProd na1 A1 B1 ->
    Σ ;;; Γ ⊢ a' ≤A[Conv] a'' : A1 ->
    Σ ;;; Γ ⊢ a' ≤A[Conv] a'' : A.

(** Align fixpoint declaration-type comparisons at the left derivation's sort.
   The first comparison supplies the middle type's sorting at that index. *)
Definition MfixSortAlignStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ A B C s s',
    Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s ->
    Σ ;;; Γ ⊢ B ≤A[Conv] C : tSort s' ->
    Σ ;;; Γ ⊢ B ≤A[Conv] C : tSort s.

(** Move fixpoint body comparisons to the left block's context and declared
   type. Relating the whole blocks supplies the context conversion required
   for this transport. *)
Definition MfixBodyAlignStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ mfix mfix' d d' d'' s,
    cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ d.(dtype) ≤A[Conv] d'.(dtype) : tSort s ->
    Σ ;;; Γ ,,, fix_context mfix ⊢ d.(dbody) ≤A[Conv] d'.(dbody)
      : lift0 #|fix_context mfix| d.(dtype) ->
    Σ ;;; Γ ,,, fix_context mfix' ⊢ d'.(dbody) ≤A[Conv] d''.(dbody)
      : lift0 #|fix_context mfix'| d'.(dtype) ->
    Σ ;;; Γ ,,, fix_context mfix ⊢ d'.(dbody) ≤A[Conv] d''.(dbody)
      : lift0 #|fix_context mfix| d.(dtype).

(** Sort relevance is independent of the sorting derivation.
   [PCUICRelevanceUnique.rel_sort_unique_of_agree] derives this from type
   agreement and constructor injectivity. *)
Definition RelSortUniqueStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ A s s',
    Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- A : tSort s' ->
    isSortRel s Irrelevant -> isSortRel s' Irrelevant.

(** Compose a constructor spine's result-type comparison with conversion of
   the expected type. This is the sort-indexed transitivity needed to rebuild
   [cd_Construct]. *)
Definition ConstructReindexStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ T A B s S,
    Σ ;;; Γ |- A : tSort s ->
    Σ ;;; Γ ⊢ T ≤A[Conv] A : tSort s ->
    Σ ;;; Γ ⊢ A ≤D[Conv] B : tSort S ->
    Σ ;;; Γ ⊢ T ≤A[Conv] B : tSort S.

(** Compose a cofixpoint's declared-type comparison with conversion of the
   expected type. This reindexing is kept explicit because importing the
   transitivity proof would create a dependency cycle. *)
Definition CoFixReindexStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ mfix idx decl A B s S,
    nth_error mfix idx = Some decl ->
    wf_cofixpoint Σ mfix ->
    Σ ;;; Γ |- A : tSort s ->
    Σ ;;; Γ ⊢ decl.(dtype) ≤A[Conv] A : tSort s ->
    Σ ;;; Γ ⊢ A ≤D[Conv] B : tSort S ->
    Σ ;;; Γ ⊢ decl.(dtype) ≤A[Conv] B : tSort S.

(** Compare projection type indices when the record parameters and universe
   instance change. Declaration and spine premises connect both
   substitutions; the projection comparisons themselves use their induction
   hypotheses. *)
Definition ProjIndicesStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ (i : inductive) mdecl idecl univ univ'
    args args' s S t,
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) univ ->
    consistent_instance_ext Σ mdecl.(ind_universes) univ' ->
    cmp_universe_instance (compare_universe Σ Conv) univ univ' ->
    conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
      Γ (idecl.(ind_type)@[univ]) args args' (tSort s) ->
    Σ ;;; Γ |- mkApps (tInd i univ) args : tSort S ->
    Σ ;;; Γ |- mkApps (tInd i univ') args' : tSort S ->
    Σ ;;; Γ |- t : mkApps (tInd i univ) args ->
    Alli (fun _ pd => ∑ S',
            Σ ;;; Γ ⊢ subst0 (t :: List.rev args) pd.(proj_type)@[univ]
                 ≤A[Conv] subst0 (t :: List.rev args') pd.(proj_type)@[univ']
                 : tSort S')
         0 idecl.(ind_projs).

(** The irrelevant half of [case_ctor_fires], named rather than proved: the
    step is [wh_iota_irrel], whose conversion premise between the lifted case
    type and the branch type is not supplied by [inversion_Case].  It is the
    same content as [gaps_iota_irrel_rhs] of PCUICCumulTyping.v seen from the
    reduction side. *)
(** [REDUCTION]. Consumed by PCUICConstructSpine (hIrrelFires). *)
(** The irrelevant half of [case_ctor_fires]. *)
Definition IrrelFiresStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ ci p ind k u args brs indices mdecl idecl,
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ;;; Γ |- mkApps (tConstruct ind k u) args
             : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    is_irrelevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    ∑ v, Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ind k u) args) brs ⇝w v.

(** Validity's residue, now a SINGLE fact, about the parameters of an applied
    inductive.  Two of the three fields of [IndParamsStatement] are proved: the case
    predicate's spine by [case_predicate_spine_subst] (PCUICCasePredicate.v),
    and the projection's stored type by [projection_type_valid]
    (PCUICProjTypeValid.v), which needs nothing beyond [wf Σ].  So only this
    one travels. *)
(** [REDUCTION]. Consumed by PCUICConvAssembly (vgp). *)
(** The [cd_Construct] residue of (O4), [hConstructReindex] of
    Conversion/Legacy/PCUICAlgoConvType.v.  Same content and same reason as
    [hCoFixReindex] just below: [cd_Construct] now walks its spine against
    [type_of_constructor] and carries the re-indexing from the type the spine
    ends at to its conclusion type, so (O4) has to compose that premise with
    the type comparison it is handed. *)
(** [REDUCTION]. Consumed by PCUICConvAssembly (hConstructReindex). *)
(** The environment-quantified [ConstructReindexStatement]. *)
Definition ConstructReindexEnvStatement {cf : checker_flags} : Type :=
    forall Σ : global_env_ext, wf Σ -> @ConstructReindexStatement cf Σ.

(** Environment-uniform cofixpoint reindexing. It stays an explicit dependency
   because the legacy transitivity proof itself uses type conversion. *)
Definition CoFixReindexEnvStatement {cf : checker_flags} : Type :=
    forall Σ : global_env_ext, wf Σ -> @CoFixReindexStatement cf Σ.

(** Environment-uniform uniqueness of the relevance of a type's sorting
   derivation, used when assembling algorithmic type conversion. *)
Definition RelSortUniqueEnvStatement {cf : checker_flags} : Type :=
    forall Σ : global_env_ext, wf Σ -> @RelSortUniqueStatement cf Σ.

(** [REDUCTION]. Consumed by PCUICConvAssembly (hProjIndices). *)
(** The environment-quantified [ProjIndicesStatement]. *)
Definition ProjIndicesEnvStatement {cf : checker_flags} : Type :=
    forall Σ : global_env_ext, wf Σ -> @ProjIndicesStatement cf Σ.

(* Placeholder for completeness of case comparison with neutral scrutinees.
   Its conclusion is the entire remaining case, rather than an independent
   structural lemma. *)
Definition CaseNeutralStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb ci p p' pty ps c cn cn' brs brs' typs indices mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl
                         idecl indices predctx ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       ptm brs ->
    cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
                    (compare_universe Σ Conv) Γ p p' pty ps ->
    cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ p brs brs'
                   typs ->
    Σ ;;; Γ |- cn : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ |- cn' : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    whne Σ Γ cn -> whne Σ Γ cn' ->
    Σ ;;; Γ ⊢ cn ≤D[Conv] cn'
         : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ |- tCase ci p cn brs : mkApps ptm (indices ++ [c]) ->
    Σ ;;; Γ |- tCase ci p' cn' brs' : mkApps ptm (indices ++ [c]) ->
    Σ ;;; Γ ⊢ tCase ci p cn brs ≤A[pb] tCase ci p' cn' brs'
         : mkApps ptm (indices ++ [c]).

(** Placeholder for transitivity of neutral case comparison. It includes
   predicate and branch context transport and the reversed scrutinee
   comparison; callers should account for this dependency explicitly. *)
Definition CaseTransStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb pb' ci p p' c c' brs brs' v T T',
    Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs' ▹ T ->
    Σ ;;; Γ ⊢ tCase ci p' c' brs' ~N[pb'] v ▹ T' ->
    Σ ;;; Γ ⊢ tCase ci p c brs ~N[Conv] v ▹ T.

(* Refuted interface retained for its counterexample in [PCUICNoBlock]: the
   syntactic blocking predicate also includes well-typed redexes. *)
Definition NoBlockStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ t A,
    Σ ;;; Γ |- t : A -> whblocked (Σ := Σ) Γ t -> False.
