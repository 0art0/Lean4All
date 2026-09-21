(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
  PCUICCumulativitySpec PCUICTyping PCUICLiftSubst PCUICCases
  PCUICValidity.

Local Open Scope type_scope.
Import MRMonadNotation.

(* Named retyping obligations shared by the typing and conversion layers. The
   first asks for typing of the iota reduct, obtained by substituting
   constructor arguments into the typed branch. Longer notes:
   [proof-commentary.md#pcuicopenstatementscore]. *)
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
    that projects the single branch instead of selecting one.

    The sorting of the case's result type under the branch context is a
    PREMISE, not part of the obligation.  It is an instance of endpoint
    typing, so no proof of this statement could supply it; and no consumer
    needs it supplied, since in an induction over [cumulSpec0] it is the
    induction hypothesis on the rule's own conversion premise. *)
Definition IotaIrrelRhsStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ci mdecl idecl cdecl indices c p brs br s,
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
  let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices) p.(puinst)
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
  (Σ ;;; Γ ,,, cbty.1 |- lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))
     : tSort s) ->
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

(** One-hole substitution congruence, proved by
   [PCUICSubstCongr.conv_subst0_statement] using beta conversion on both
   sides and application congruence. *)
Definition ConvSubst0Statement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ na A B s u u',
  Σ ;;; Γ ,, vass na A |- B : tSort s ->
  Σ ;;; Γ |- u : A ->
  Σ ;;; Γ |- u' : A ->
  cumulSpec0 typing Σ Γ Conv u u' A ->
  cumulSpec0 typing Σ Γ Conv (B {0 := u}) (B {0 := u'}) (tSort s).

(** Substitution congruence for a projection type when its scrutinee changes.
   Substitute parameters first, then apply one-hole congruence under the
   record binder; [IndParamsStatement] supplies the parameter substitution. *)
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

(** Retype the right case using its mirrored predicate and branch premises.
   The remaining obligations transport the scrutinee to the right parameter
   spine and convert the resulting motive type to the left one. *)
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
       × cumulSpec0 typing Σ Γ Conv (mkApps ptm' (indices' ++ [c']))
           (mkApps ptm (indices ++ [c])) (tSort s).
(** (G9) Beta, as a RETYPING rather than a conversion.  Under induction on
    typing the redex arrives as [type_App]'s conclusion, so the lambda is
    typed at the application's product and not at one of its own, and closing
    the case needs inversion of a [tLambda] typing, injectivity of [tProd] for
    [cumulSpec0] and congruence of substitution.  The note on
    [beta_obligation] in Conversion/PCUICConvCheckSound.v says why none of the
    three is available; this is that obligation with the conversion replaced
    by the retyping it is used for. *)
Definition BetaRhsStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ na A b a T,
  Σ ;;; Γ |- tApp (tLambda na A b) a : T ->
  Σ ;;; Γ |- b {0 := a} : T.
