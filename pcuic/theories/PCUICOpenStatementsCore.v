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

(* (G2a') iota at an IRRELEVANT type is a THEOREM,
   PCUICIotaTyping.iota_irrel_rhs_typing, fed by
   Conversion/PCUICIotaIrrelSubslet.iota_irrel_rhs.  Its two consumers state
   it themselves: this file names only what is still open. *)

(* (G2b) fix unfolding is a THEOREM, PCUICFixTyping.fix_rhs_typing, which
   states it itself; it is not an open obligation and so is not named here. *)

(** (G2c) CoFix unfolding under a case. This interface is discharged by
    [PCUICCoFixCaseTyping.cofix_case_rhs_typing], using unary normalization
    and the existing let-free inductive-telescope premise, without conversion
    endpoint typing. It is no longer an argument of [cumul_typing]. *)
Definition CoFixCaseRhsStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ip p mfix idx args narg fn brs T,
  Σ ;;; Γ |- tCase ip p (mkApps (tCoFix mfix idx) args) brs : T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  Σ ;;; Γ |- tCase ip p (mkApps fn args) brs : T.

(* (G2d) cofix unfolding under a projection is a THEOREM,
   Conversion/PCUICCoFixTyping.cofix_proj_rhs_typing. *)

(** (G2e) Projection.  This one IS an inversion: the argument's type has to
    be read off the constructor spine. *)
Definition ProjRhsStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ p args u arg T,
  Σ ;;; Γ |- tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) : T ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  Σ ;;; Γ |- arg : T.

(* (G4) one-hole substitution congruence is a THEOREM,
   Typing/PCUICSubstCongr.conv_subst0. *)

(* Substitution congruence for a projection type when its scrutinee changes
   is a THEOREM, Typing/PCUICSubstCongr.conv_subst_proj_of_ind_params, given
   [IndParamsStatement].  Its clients take that statement instead. *)

(** Retype the right case using its mirrored predicate and branch premises.
   The remaining obligations transport the scrutinee to the right parameter
   spine and convert the resulting motive type to the left one.

   The predicate's arguments are compared along the INDUCTIVE'S DECLARED
   telescope, at the left predicate's instance, which is the telescope
   [cumul_Case] pins its own comparison to and the one the two
   [case_side_conditions] walk with their [ctx_inst]. A free list of types
   here would leave each argument with two unrelated types, and moving the
   comparison from one to the other is type agreement, which is itself
   proved from endpoint typing. *)
Definition CaseRightStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl,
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
    (compare_universe Σ Conv) Γ p p'
    (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)])) ps ->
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
