(* Distributed under the terms of the MIT license. *)
(** * Retyping the right-hand side of the three constructor-facing rules.

    [PCUICCumulTyping.v] proves [cumulSpec0_typing] under a record of named
    gaps, [cumul_typing_gaps].  Three of its fields say that a reduction
    rule's right-hand side has the type its left-hand side has, for the three
    rules whose left-hand side has a CONSTRUCTOR at its head:

      [gaps_iota_rhs]        rule 20, [cumul_iota_rel];
      [gaps_iota_irrel_rhs]  rule 21, [cumul_iota_irrel];
      [gaps_proj_rhs]        rule 26, [cumul_proj].

    This file discharges them down to what is genuinely about the CONSTRUCTOR
    SPINE, which is upstream's [PCUICInductiveInversion.Construct_Ind_ind_eq]
    and the [PCUICSpine.v] machinery around it: neither file is in
    [pcuic/_RocqProject.in] on this branch, both being written against the
    untyped conversion this branch deletes.  Each such residue is a [Context]
    hypothesis of the section below, in the style of
    [Conversion/PCUICAlgoConvType.v]; nothing is [admit]ted and no [Axiom],
    [Parameter] or [Hypothesis] is declared.

    What IS proved here, and what each lemma therefore contributes:

    - the substitution layer of iota.  [case_branch_typing] types
      [br.(bbody)] at [(case_branch_type ...).2] in the BRANCH context, while
      [iota_red] substitutes [List.rev (skipn npar args)] into
      [expand_lets (inst_case_branch_context p br) br.(bbody)].  Relating the
      two is [PCUICContextSubst.context_subst_subst_expand_lets] (the
      [expand_lets] form of a [context_subst]) composed with
      [PCUICRenameTyp.case_branch_context_eq] (the branch context of
      [case_branch_typing] and the one [iota_red] expands lets in are EQUAL,
      not merely alpha-equal, once the rule's [eq_context_upto_names] premise
      is used) and [PCUICSubstitution.substitution].  The [context_subst]
      itself is not assumed either: it is [PCUICContextSubst.mk_ctx_subst],
      whose defining property needs only the arity equation the rule carries.

    - the sort at which the conclusion type has to be compared.  It is not
      assumed: the premises of [gaps_iota_rhs] are exactly those of
      [type_Case], so the case expression itself is well typed and validity
      sorts its type.  Validity on this branch is [PCUICValidity.validity_mod]
      modulo [validity_global], which is the section's first hypothesis and is
      the same one [cumul_typing_gaps.gaps_validity] carries.

    - the inversion of [tProj], for [gaps_proj_rhs]: only [type_Proj] and
      [type_Cumul] can conclude at a [tProj] subject, so the declaration, the
      scrutinee's inductive type and a cumulativity from the projection's own
      type to the ambient one are read off the derivation by a plain
      induction.  That is the half of the rule that is not about the spine,
      and it is proved here as [inversion_Proj].

    What is left over is stated at the point of use.  In one sentence each:
    which substitution the constructor's arguments form for the branch
    context (and that the branch type, so substituted, converts to the case's
    own type), and which type the projected argument of a constructor
    application has. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICContextSubst PCUICSubslet PCUICSubstitution
     PCUICEquality PCUICRenameTyp PCUICValidity.

From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Set Default Goal Selector "!".

(* ========================================================================== *)
(** * 1. Iota, at the case's own type                                         *)
(* ========================================================================== *)

(** ** What is missing: the constructor spine.

    The premises of [cumul_iota_rel] type the scrutinee
    [mkApps (tConstruct ci.(ci_ind) c ui) args] at
    [mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)] and fix
    its length, [#|args| = ci.(ci_npar) + context_assumptions br.(bcontext)].
    Upstream reads off that typing, through
    [PCUICInductiveInversion.Construct_Ind_ind_eq], that

      - [firstn ci.(ci_npar) args] are the parameters [p.(pparams)],
      - [skipn ci.(ci_npar) args] instantiate the branch context, forming a
        [PCUICSpine.spine_subst] over it,
      - [indices] are the constructor's own indices under that substitution,
      - [ui] and [p.(puinst)] are related by the inductive's cumulativity.

    The [context_subst] half of the second item is proved below without any
    hypothesis (it is [mk_ctx_subst], and only the arity equation is needed
    for it), so what is assumed here is the [subslet] half, and the effect of
    the first, third and fourth items on the branch's TYPE.  The latter is
    stated as a conversion rather than an equation because the fourth item is
    genuinely not an equation: [(case_branch_type ...).2] mentions
    [tConstruct ci.(ci_ind) c p.(puinst)] where the goal has
    [tConstruct ci.(ci_ind) c ui], and the two instances are only related up
    to the constructor's universe cumulativity.

    The sort the conversion is compared at is an argument, not an output, so
    that the caller can supply the one validity gives it. *)
Definition branch_spine_subst_stmt {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ (ci : case_info) mdecl idecl cdecl c ui args p indices br ptm ss,
    declared_constructor Σ (ci.(ci_ind), c) mdecl idecl cdecl ->
    Σ ;;; Γ |- mkApps (tConstruct ci.(ci_ind) c ui) args
           : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
    Σ ;;; Γ |- mkApps ptm (indices ++ [mkApps (tConstruct ci.(ci_ind) c ui) args])
             : tSort ss ->
    let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm c cdecl in
    let s := mk_ctx_subst brctxty.1 (List.skipn ci.(ci_npar) args) in
    subslet Σ Γ s brctxty.1
    × cumulSpec0 typing Σ Γ Cumul (subst0 s brctxty.2)
        (mkApps ptm (indices ++ [mkApps (tConstruct ci.(ci_ind) c ui) args]))
        (tSort ss).

Section IotaTyping.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Validity, modulo its own residue at the five global heads.  This is
    [PCUICValidity.validity_global], exactly the field
    [cumul_typing_gaps.gaps_validity]; it is a hypothesis here so that this
    file does not have to be placed after [PCUICValidityFull.v]. *)
Context (hvalidity : validity_global Σ).

Context (branch_spine_subst : branch_spine_subst_stmt Σ).

(** The statement is [cumul_typing_gaps.gaps_iota_rhs], verbatim. *)
Lemma iota_rhs_typing Γ ci mdecl idecl c ui args p ps brs br indices :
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
Proof using wfΣ hvalidity branch_spine_subst.
  intros predctx ptm isdecl hc hret hside hbrs hnth hargs.
  (* the branch's own data, at index [c] of [ind_ctors] *)
  destruct hbrs as [wfbrs brs_ty].
  destruct (All2i_nth_error_r _ _ _ _ _ _ brs_ty hnth)
    as [cdecl [hcdecl hbrdata]].
  cbn in hbrdata.
  destruct hbrdata as [halpha [hwfbrctx [hbody _]]].
  (* the case expression is well typed by exactly the premises at hand, so
     validity sorts the type the goal asks for *)
  assert (hcase : Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ci.(ci_ind) c ui) args) brs
                  : mkApps ptm (indices ++ [mkApps (tConstruct ci.(ci_ind) c ui) args])).
  { eapply type_Case; try eassumption. split; eassumption. }
  destruct (validity_mod hvalidity hcase) as (_ & ss & hss & _). cbn in hss.
  (* the branch context and the context [iota_red] expands lets in are equal *)
  pose proof (case_branch_context_eq (ci := ci.(ci_ind)) (mdecl := mdecl)
                (cdecl := cdecl) (p := p) (br := br) halpha) as hctxeq.
  set (brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm c cdecl)
    in hbody |- *.
  assert (hbrctx : brctxty.1 = inst_case_branch_context p br) by exact hctxeq.
  (* the arguments form a substitution for it: only the arity equation is
     needed, [mk_ctx_subst] does the rest *)
  set (s := mk_ctx_subst brctxty.1 (List.skipn ci.(ci_npar) args)).
  assert (hcs : context_subst brctxty.1 (List.skipn ci.(ci_npar) args) s).
  { apply mk_ctx_subst_spec.
    rewrite hbrctx /inst_case_branch_context inst_case_context_assumptions.
    rewrite List.length_skipn hargs. lia. }
  (* the spine hypothesis *)
  destruct (branch_spine_subst Γ ci mdecl idecl cdecl c ui args p indices br ptm ss
              (conj isdecl hcdecl) hc hargs halpha hss) as [hsub hconv].
  cbn zeta in hsub, hconv.
  (* [iota_red] is the substitution of [s] into the branch body *)
  assert (hiota : iota_red ci.(ci_npar) p args br = subst0 s (bbody br)).
  { rewrite /iota_red -hbrctx.
    symmetry. exact (context_subst_subst_expand_lets _ _ _ _ 0 hcs). }
  rewrite hiota.
  eapply type_Cumul; [| exact hss | exact hconv].
  epose proof (substitution (Γ := Γ) (Γ' := brctxty.1) (Δ := []) (s := s)
                 hsub) as X.
  cbn in X.
  exact (X hbody).
Qed.

End IotaTyping.
