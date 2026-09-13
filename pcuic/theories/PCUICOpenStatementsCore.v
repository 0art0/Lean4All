(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
  PCUICCumulativitySpec PCUICTyping PCUICLiftSubst PCUICCases
  PCUICValidity.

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
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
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
(** PROVED, in Typing/PCUICSubstCongr.v: [conv_subst0_statement].  The hole
    is the LAST variable, so the substitution is a beta redex, and the
    statement follows from [cumul_beta] at [u] and at [u'], [cumul_App] on
    the common head [tLambda na A B], and [cumul_Trans].  The two TYPING
    premises are what [cumul_beta] asks for, mirroring [type_App]; both call
    sites sit inside an induction that has just produced them.  It is kept
    here, named, because the census reads this file. *)
Definition ConvSubst0Statement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ na A B s u u',
  Σ ;;; Γ ,, vass na A |- B : tSort s ->
  Σ ;;; Γ |- u : A ->
  Σ ;;; Γ |- u' : A ->
  cumulSpec0 typing Σ Γ Conv u u' A ->
  cumulSpec0 typing Σ Γ Conv (B {0 := u}) (B {0 := u'}) (tSort s).

(** (G5) The same congruence in the shape case 14 ([cumul_Proj], right)
    needs it: the projection's type is substituted with the scrutinee and
    the reversed parameter spine, and only the scrutinee moves.  It is a
    separate statement from (G4) because the hole is under the spine rather
    than at the end. *)
(** REDUCED, in Typing/PCUICSubstCongr.v, to [IndParamsStatement] alone, by
    [conv_subst_proj_of_ind_params]: [subst_app_simpl] peels the scrutinee off
    the front of the list, which leaves (G4) at the projection's type with the
    parameters in, and typing THAT under the record binder is
    [PCUICValidityProj.proj_type_under_record_binder].  So (G5) costs no open
    statement of its own: it rests on the parameter subslet, which is what
    [PCUICValidityFull.validity_proj_of_ind_params] rests on too.

    Three changes to the shape, all forced by that proof and all free at the
    two call sites, which are the [cumul_Proj] cases of
    [PCUICCumulTyping.cumulSpec0_typing] and [PCUICWhredSR.whred1_sr].  The
    type is the DECLARATION's [proj_type], not an arbitrary [pty], since only
    the declaration's own type is typed under the record binder.  The RIGHT
    scrutinee is typed, which is what (G4) asks for.  And the sort is RETURNED
    rather than taken: it is the one [proj_type_under_record_binder] produces,
    the same for both sides by construction, where reconciling it with the
    sort of a given typing of the left substituted type would need uniqueness
    of types.  The consumer's [type_Cumul] step takes the returned sort and is
    no longer than it was. *)
Definition ConvSubstProjStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ p mdecl idecl cdecl pdecl u args c c',
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = ind_npars mdecl ->
  Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
  Σ ;;; Γ |- c' : mkApps (tInd p.(proj_ind) u) args ->
  cumulSpec0 typing Σ Γ Conv c c' (mkApps (tInd p.(proj_ind) u) args) ->
  ∑ s, (Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s)
     × (Σ ;;; Γ |- subst0 (c' :: List.rev args) pdecl.(proj_type)@[u] : tSort s)
     × cumulSpec0 typing Σ Γ Conv
         (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
         (subst0 (c' :: List.rev args) pdecl.(proj_type)@[u]) (tSort s).

(** (G8) Case 13 ([cumul_Case], right), again with exactly the rule's
    premises.  Retyping [tCase ci p' c' brs'] asks for the whole of
    [case_side_conditions] and [case_branch_typing] transported from [p] to
    [p'] along the predicate conversion, and the two instantiated case
    contexts are built by substituting the two parameter lists into the same
    declaration context, so relating them declaration by declaration (which
    is what [context_cumulativity_typing] would then consume) is a
    substitution/spine lemma.

    IT IS SMALLER NOW.  [cumul_Case] carries the four MIRROR premises at [p'],
    so its right half types [tCase ci p' c' brs'] by [type_Case] at the motive
    built from [p'].  Two things are left and they are all this statement now
    asks for: the SCRUTINEE retyped from [p]'s parameter spine to [p']'s, and
    the passage from the [p'] motive to the type the rule concludes at, which
    is the type level congruence for [tCase], with its sort.  The transports
    of [case_side_conditions] and [case_branch_typing] from [p] to [p'] along
    the predicate conversion are gone from it.  Section 124 of TO_REVIEW.md. *)
Definition CaseRightStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl,
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
  cumul_predicate (fun Δ x y z => cumulSpec0 typing Σ Δ Conv x y z)
    (compare_universe Σ Conv) Γ p p' pty ps ->
  cumulSpec0 typing Σ Γ Conv c c'
    (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  cumul_branches (fun Δ x y z => cumulSpec0 typing Σ Δ Conv x y z)
    Γ p brs brs' typs ->
  ∑ s, (Σ ;;; Γ |- c'
          : mkApps (tInd ci.(ci_ind) p'.(puinst)) (p'.(pparams) ++ indices'))
       × (Σ ;;; Γ |- mkApps ptm (indices ++ [c]) : tSort s)
       × cumulSpec0 typing Σ Γ Cumul (mkApps ptm' (indices' ++ [c']))
           (mkApps ptm (indices ++ [c])) (tSort s).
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
