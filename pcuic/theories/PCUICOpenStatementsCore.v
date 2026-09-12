(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
  PCUICCumulativitySpec PCUICTyping PCUICLiftSubst PCUICCases
  PCUICValidity
  Conversion.PCUICNormal Conversion.PCUICAlgoConv
  Conversion.PCUICSortRelevance.

Local Open Scope type_scope.
Import MRMonadNotation.

(* ========================================================================== *)
(** * The open statements the TYPING layer needs                              *)
(*                                                                            *)
(*  This is the upstream half of the census.  Conversion/PCUICOpenStatements.v *)
(*  holds the statements of the algorithmic layer and requires this file, so   *)
(*  the two together are the whole inventory and neither restates the other.   *)
(*                                                                            *)
(*  The split is forced by build order and nothing else: PCUICCumulTyping.v    *)
(*  and PCUICWhredSR.v need these statements, and the algorithmic statements   *)
(*  file sits far downstream of them, since it mentions the four judgements.   *)
(*  Putting these nine here is what lets every consumer NAME the obligation    *)
(*  it depends on instead of writing it out again, which is what              *)
(*  PCUICWhredSR.v and PCUICIotaTyping.v were each doing by hand.              *)
(*                                                                            *)
(*  (G1), validity, needs no statement here: it already has a name,            *)
(*  [validity_global] of PCUICValidity.v, and is itself open modulo its own    *)
(*  residue at the five global heads.                                         *)
(*                                                                            *)
(*  All nine are REDUCTIONS in the sense of the census: each is strictly       *)
(*  smaller than the theorem it serves, being that one rule's right-hand side  *)
(*  retyped under exactly that rule's own premises, rather than the theorem    *)
(*  restricted to a case.                                                     *)
(* ========================================================================== *)

(** (G2a) to (G2e).  The five right halves whose right-hand side is a reduct
    of the left-hand side, one field each.

    One field of subject reduction for a step of [red1] would cover all
    five, and would be far more than any of them needs: [red1] also has
    beta, zeta, delta, eta and every congruence, and none of those arises
    here.  Each field below asks only that THIS rule's right-hand side has
    the type its left-hand side has, under exactly this rule's own premises,
    so what is missing is visible per rule rather than hidden behind one
    theorem.
    Note also that no conversion step is involved in any of them: the type
    index is literally the same on both sides, so [cumul_Cumul] is of no use
    and the content is entirely the retyping. *)

(** (G2a) Iota.  The branch body, substituted, has the type the whole case
    has.  [case_branch_typing] types [br.(bbody)] at [(case_branch_type ...).2]
    in the branch context, so this is a substitution and spine obligation,
    not an inversion one. *)
Definition IotaRhsStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ci mdecl idecl c ui args p ps brs br indices,
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ |- mkApps (tConstruct ci.(ci_ind) c ui) args
         : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  Σ ;;; Γ |- iota_red ci.(ci_npar) p args br
         : mkApps ptm (indices ++ [mkApps (tConstruct ci.(ci_ind) c ui) args]).

(** (G2a') Iota at an IRRELEVANT type.  Same shape as (G2a), for the rule
    that projects the single branch instead of selecting one. *)
Definition IotaIrrelRhsStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ci mdecl idecl cdecl indices c p brs br s,
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
  let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(puinst)
                      p.(pcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                      cbty.1 cbty.1) in
  Σ ;;; Γ |- tCase ci p c brs : mkApps ptm (indices ++ [c]) ->
  is_irrelevant typing Σ Γ
    (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  nth_error brs 0 = Some br ->
  cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv
    (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
  Σ ;;; Γ |- iota_red 0 p (get_proj c) br : mkApps ptm (indices ++ [c]).

(** (G2b) Fix unfolding.  All of the rule's guard premises are kept, so the
    field is as weak as the rule allows. *)
Definition FixRhsStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ mfix idx args narg fn arg Targ T,
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg args = true ->
  nth_error args narg = Some arg ->
  Σ ;;; Γ |- arg : Targ ->
  is_relevant typing Σ Γ Targ ->
  Σ ;;; Γ |- mkApps fn args : T.

(** (G2c) CoFix unfolding, under a case. *)
Definition CoFixCaseRhsStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ip p mfix idx args narg fn brs T,
  Σ ;;; Γ |- tCase ip p (mkApps (tCoFix mfix idx) args) brs : T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  Σ ;;; Γ |- tCase ip p (mkApps fn args) brs : T.

(** (G2d) CoFix unfolding, under a projection. *)
Definition CoFixProjRhsStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ p mfix idx args narg fn T,
  Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix idx) args) : T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  Σ ;;; Γ |- tProj p (mkApps fn args) : T.

(** (G2e) Projection.  This one IS an inversion: the argument's type has to
    be read off the constructor spine. *)
Definition ProjRhsStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ p args u arg T,
  Σ ;;; Γ |- tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) : T ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  Σ ;;; Γ |- arg : T.

(** (G4) Typed conversion is a congruence for substitution, at one hole.
    This is the rule [cumulSpec0] does not have and that [cumul_Cumul]
    cannot manufacture; it is the whole of what case 9 ([cumul_App], right)
    is missing, the rest of that half being [type_App], [substitution0] and
    [PCUICValidity.inversion_Prod_codom]. *)
Definition ConvSubst0Statement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ na A B s u u',
  Σ ;;; Γ ,, vass na A |- B : tSort s ->
  cumulSpec0 typing Σ Γ Conv u u' A ->
  cumulSpec0 typing Σ Γ Conv (B {0 := u}) (B {0 := u'}) (tSort s).

(** (G5) The same congruence in the shape case 14 ([cumul_Proj], right)
    needs it: the projection's type is substituted with the scrutinee and
    the reversed parameter spine, and only the scrutinee moves.  It is a
    separate field because [c :: List.rev args] is a substitution for the
    projection's context, and exhibiting it as one is the spine machinery
    this branch does not have. *)
Definition ConvSubstProjStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ind ui args c c' pty s,
  Σ ;;; Γ |- c : mkApps (tInd ind ui) args ->
  cumulSpec0 typing Σ Γ Conv c c' (mkApps (tInd ind ui) args) ->
  Σ ;;; Γ |- subst0 (c :: List.rev args) pty : tSort s ->
  cumulSpec0 typing Σ Γ Conv (subst0 (c :: List.rev args) pty)
    (subst0 (c' :: List.rev args) pty) (tSort s).

(** (G8) Case 13 ([cumul_Case], right), again with exactly the rule's
    premises.  Retyping [tCase ci p' c' brs'] asks for the whole of
    [case_side_conditions] and [case_branch_typing] transported from [p] to
    [p'] along the predicate conversion, and the two instantiated case
    contexts are built by substituting the two parameter lists into the same
    declaration context, so relating them declaration by declaration (which
    is what [context_cumulativity_typing] would then consume) is a
    substitution/spine lemma; the conclusion type is built from [p], so
    validity is needed for the final [type_Cumul] as well. *)
Definition CaseRightStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl,
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  cumul_predicate (fun Δ x y z => cumulSpec0 typing Σ Δ Conv x y z)
    (compare_universe Σ Conv) Γ p p' pty ps ->
  cumulSpec0 typing Σ Γ Conv c c'
    (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  cumul_branches (fun Δ x y z => cumulSpec0 typing Σ Δ Conv x y z)
    Γ p brs brs' typs ->
  Σ ;;; Γ |- tCase ci p' c' brs' : mkApps ptm (indices ++ [c]).
(** (G9) Beta, as a RETYPING rather than a conversion.  Under induction on
    typing the redex arrives as [type_App]'s conclusion, so the lambda is
    typed at the application's product and not at one of its own, and closing
    the case needs inversion of a [tLambda] typing, injectivity of [tProd] for
    [cumulSpec0] and congruence of substitution.  The note on
    [beta_obligation] in Conversion/PCUICAlgoConvSound.v says why none of the
    three is available; this is that obligation with the conversion replaced
    by the retyping it is used for. *)
Definition BetaRhsStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ na A b a T,
  Σ ;;; Γ |- tApp (tLambda na A b) a : T ->
  Σ ;;; Γ |- b {0 := a} : T.

(* ========================================================================== *)
(** * (G10) Inversion of a let-in typed at a sort                             *)
(*                                                                            *)
(*  The one thing a TELESCOPE with a let-in costs.  Running an [arity_spine]   *)
(*  down [it_mkProd_or_LetIn Delta C] has to step through each declaration of  *)
(*  the telescope, and [arity_spine_def] asks for the body of the let typed    *)
(*  at a SORT in the extended context.  What a derivation of the telescope at  *)
(*  a sort gives is [type_LetIn]'s premise, the body typed at an ARBITRARY     *)
(*  type, plus a chain from [tLetIn na b A that_type] to the sort; closing the *)
(*  gap means reading that chain backwards, and the zeta step it starts with   *)
(*  needs the body's type to have a type, which is validity.                  *)
(*                                                                            *)
(*  Upstream has it as the let-in case of                                     *)
(*  [PCUICSpine.type_it_mkProd_or_LetIn_inv], proved through                   *)
(*  [ws_cumul_pb_LetIn_l_inv] and [ws_cumul_pb_Sort_r_inv], both of which come *)
(*  from confluence of the untyped reduction.  PCUICSpine.v is not on this     *)
(*  branch and neither is confluence, so it is parked here.                    *)
(*                                                                            *)
(*  It is the LAST thing between Property 1 and                                *)
(*  [PCUICIndSpine.telescope_chain_app]: section 119 of TO_REVIEW.md records    *)
(*  that [PCUICConstructSpine.telescope_chain_app_of_inj] proves that          *)
(*  statement from Property 1 and this one alone, and that the SHAPE reading    *)
(*  of the same fact, [ind_arity_upto_tProd_inv], needs Property 1 and its     *)
(*  reduction half only.  The [tProd] half of the same inversion is PROVED,    *)
(*  as [PCUICValidity.inversion_Prod_codom]: there [type_Prod] already types   *)
(*  the codomain at a sort, so nothing has to be read backwards.               *)
(* ========================================================================== *)

Definition LetInSortInvStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ na b A D s,
    Σ ;;; Γ |- tLetIn na b A D : tSort s ->
    ∑ s', Σ ;;; Γ ,, vdef na b A |- D : tSort s'.

(* ========================================================================== *)
(** * Injectivity and no confusion for type constructors, in ONE statement    *)
(*                                                                            *)
(*  The shape Meven Lennon-Bertrand isolates as Property 1 of What Does It    *)
(*  Take to Certify a Conversion Checker, FSCD 2025, and which                *)
(*  CoqHott/logrel-coq states on the [fscd25] branch as                       *)
(*                                                                            *)
(*    Class TypeConstructorsInj := { ty_conv_inj Γ T T' (nfT : isType T)      *)
(*                                     (nfT' : isType T') :                   *)
(*                                   [Γ |- T ≅ T'] -> type_hd_view Γ nfT nfT' }*)
(*                                                                            *)
(*  with [type_hd_view] a match on the two head constructors whose off        *)
(*  diagonal is [False].  One statement carries BOTH halves: the diagonal is  *)
(*  injectivity, the off diagonal is no confusion.  That is why it cannot be  *)
(*  added to [cumulSpec0] as a rule, as section 112 of TO_REVIEW.md records:  *)
(*  a constructor can supply the diagonal and never the off diagonal.         *)
(*                                                                            *)
(*  Two differences from the reference, both forced.  Its conversion carries  *)
(*  no type index, so its product case reads [Γ |- A' ≅ A]; here the index is *)
(*  explicit and the contravariance shows as the domain being compared at     *)
(*  [Conv] with the sides swapped.  And it has no inductive types, so the     *)
(*  applied inductive case below has no counterpart there; its spine          *)
(*  comparison is where inductive cumulativity would have entered had it not  *)
(*  been ruled out for Lean.                                                  *)
(*                                                                            *)
(*  Stated over a CHAIN rather than a single step, because that is what every *)
(*  consumer in this development has: the five statements listed in section   *)
(*  113 of TO_REVIEW.md are all about chains, and re-deriving the endpoints'  *)
(*  typing at each step in order to reduce it would need [cumulSpec0_typing], *)
(*  hence validity, hence the very facts being derived.                       *)
(* ========================================================================== *)

(** The four weak head normal TYPE shapes of this system, which is what
    [WhnfTypeShapeStatement] classifies: a sort, a product, an applied
    inductive, or a neutral.  There is no case for a lambda, a constructor
    spine, a bare cofixpoint or a primitive, because none of those is a type,
    which is the content of that statement. *)
Definition type_hd_view {cf : checker_flags} (Σ : global_env_ext)
  (Γ : context) (pb : conv_pb) (T T' : term) : Type :=
  (* both sorts: the universes are ordered *)
  (∑ s s', (T = tSort s) × (T' = tSort s') × compare_sort Σ pb s s')
  (* both products: injectivity, contravariant in the domain.  The last
     component is [cumul_Prod]'s OWN premise, [lift_typing typing Σ Γ
     (j_vass_s na A s1)], so that this case is exactly the inversion of that
     rule: the domain typed at the sort the comparison is indexed by, with the
     binder's relevance pinned.  Without it the sort of the domain and the
     index of the domain comparison need not agree, and [type_Cumul], which
     asks for both at one sort, cannot retype an argument across the
     comparison.  See section 119 of TO_REVIEW.md. *)
  + (∑ na na' A A' B B' s1 s2,
       (T = tProd na A B) × (T' = tProd na' A' B')
       × eq_binder_annot na na'
       × (Σ ;;; Γ ⊢ A' ≤S[Conv] A : tSort s1)
       × (Σ ;;; Γ ,, vass na A ⊢ B ≤S[pb] B' : tSort s2)
       × lift_typing typing Σ Γ (j_vass_s na A s1))
  (* both applied inductives: the SAME inductive, instances and spines
     related.  Positionwise at [Conv] and not through the declaration's
     variance, exactly as [cumul_Ind] compares its instances. *)
  + (∑ i u u' args args',
       (T = mkApps (tInd i u) args) × (T' = mkApps (tInd i u') args')
       × cmp_universe_instance (compare_universe Σ Conv) u u'
       × All2 (fun x y => ∑ C, Σ ;;; Γ ⊢ x ≤S[Conv] y : C) args args')
  (* both neutral: nothing is read off the shape, the conversion IS the
     information.  logrel-coq's corresponding case returns the comparison at
     the universe. *)
  + (whne Σ Γ T × whne Σ Γ T').

Section Property1.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** Property 1, at this system's chains.  Everything the five parked
    no-confusion statements ask for is an instance of it. *)
Definition ChainTypeConstructorsInj : Type :=
  forall Γ T T',
    whnf Σ Γ T -> whnf Σ Γ T' ->
    Chain Σ Γ T T' -> type_hd_view Σ Γ Cumul T T'.

End Property1.

Arguments ChainTypeConstructorsInj {cf} Σ.

(* ========================================================================== *)
(** * The reduction half, which is the reference's other class               *)
(* ========================================================================== *)

(** The reference's OTHER class, [TypeReductionComplete], at this system's
    chains: a chain between two types can be taken between their weak head
    normal forms.  Stated separately for the same reason it is a separate class
    there, and needed here for the three statements whose source is a
    TELESCOPE, since [it_mkProd_or_LetIn Δ C] is a weak head normal form only
    when [Δ] has no let: with a let it zeta-steps.

    It carries no typing hypothesis, and that is where it is stronger than the
    reference's, whose [isType] premises supply one.  The consumers have no
    typing to hand, by section 111 of TO_REVIEW.md: recovering it would need
    [cumulSpec0_typing], hence validity, hence the facts being derived. *)
Definition ChainReductionComplete {cf : checker_flags}
  (Σ : global_env_ext) : Type :=
  forall Γ T T',
    Chain Σ Γ T T' ->
    ∑ W W', @whred _ Σ Γ T W × whnf Σ Γ W
            × @whred _ Σ Γ T' W' × whnf Σ Γ W'
            × Chain Σ Γ W W'.

(** The environment-quantified forms, written as LIFTS.  They are what every
    consumer of validity in the development takes, since
    [PCUICIndSpine.telescope_chain_app_env] is derived from the first and from
    [LetInSortInvStatement] above. *)
Definition ChainTypeConstructorsInj_env {cf : checker_flags} : Type :=
  forall Σ : global_env_ext, wf Σ -> ChainTypeConstructorsInj Σ.

Definition ChainReductionComplete_env {cf : checker_flags} : Type :=
  forall Σ : global_env_ext, wf Σ -> ChainReductionComplete Σ.

Definition LetInSortInv_env {cf : checker_flags} : Type :=
  forall Σ : global_env_ext, wf Σ -> LetInSortInvStatement Σ.
