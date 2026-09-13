(* Distributed under the terms of the MIT license. *)
(** * Retyping the right-hand side of the three constructor-facing rules.

    Three rules of [cumulSpec0] say that a reduction rule's right-hand side
    has the type its left-hand side has, for the three rules whose left-hand
    side has a CONSTRUCTOR at its head:

      [IotaRhsStatement]       (G2a),  rule 20, [cumul_iota_rel];
      [IotaIrrelRhsStatement]  (G2a'), rule 21, [cumul_iota_irrel];
      [ProjRhsStatement]       (G2e),  rule 26, [cumul_proj].

    This file PROVES all three, down to what is genuinely about the
    CONSTRUCTOR SPINE, which is upstream's [PCUICInductiveInversion.Construct_Ind_ind_eq]
    and the [PCUICSpine.v] machinery around it: neither file is in
    [pcuic/_RocqProject.in] on this branch, both being written against the
    untyped conversion this branch deletes.  Each such residue is a [Context]
    hypothesis of the section below, in the style of
    [Conversion/PCUICAlgoConvType.v]; nothing is [admit]ted and no [Axiom],
    [Parameter] or [Hypothesis] is declared.  Those three spine hypotheses
    are what [PCUICCumulTyping.cumul_typing_gaps] carries, as
    [gaps_branch_spine], [gaps_iota_irrel_spine] and [gaps_proj_arg]; the
    record used to carry the three statements above instead, so the
    development paid twice and the three proofs here were reachable from
    nothing.  Section 122 of TO_REVIEW.md.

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
      assumed, and it is no longer reached through validity either: the
      premises of [gaps_iota_rhs] are exactly those of [type_Case], so the
      PREDICATE's own sort is in hand, and [branch_spine_subst_stmt] sorts the
      conclusion type at it as one of its outputs.  Section 161 of TO_REVIEW.md
      says why nothing weaker can work: the sort a conversion is stated at is
      rigid, so a conversion built at the predicate's sort cannot be moved to
      whatever sort validity happens to produce.

    - the inversion of [tProj], for (G2e): only [type_Proj] and
      [type_Cumul] can conclude at a [tProj] subject, so the declaration, the
      scrutinee's inductive type and a cumulativity from the projection's own
      type to the ambient one are read off the derivation by a plain
      induction.  That is the half of the rule that is not about the spine,
      and it is proved here as [inversion_Proj].

    - the inversion of [tCase], for (G2a'), in the same shape;
      and the arity of the projection list [make_projections] emits, which is
      [context_assumptions] of the branch context and so is exactly what
      [expand_lets] of that context leaves to be filled.

    What is left over is stated at the point of use, one named [Definition]
    per field so that a client can refer to it:

    - [branch_spine_subst_stmt]: which subslet the constructor's arguments
      form for the branch context, and that the branch type, so substituted,
      converts to the case's own type;
    - [proj_arg_typing_stmt]: which type the projected argument of a
      constructor application has;
    - [iota_irrel_rhs_stmt]: that the generated projections are well typed,
      plus two components that are artefacts of how (G2a') was
      extracted from [cumul_iota_irrel] rather than of the rule (see the
      comment on that definition).  *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICContextSubst PCUICSubslet PCUICSubstitution
     PCUICEquality PCUICGlobalEnv PCUICWeakeningEnv PCUICRenameTyp PCUICValidity
     PCUICOpenStatementsCore
     PCUICValidityFull.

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

    The SORT the conversion is compared at used to be an argument, with a bare
    sorting of the case's type as a premise, so that the caller could supply the
    one validity gives it.  That made the statement UNPROVABLE, and section 161
    of TO_REVIEW.md says why: only [cumul_Cumul] moves a [cumulSpec0]'s type
    index and it demands a conversion between the two indices, so a conversion
    built at the predicate's own sort cannot be moved to an arbitrary sort at
    which the case's type happens to be typed, and the statement quantified over
    every such sort.  The premise is therefore the PREDICATE's, [p.(preturn)]
    sorted under the predicate context together with the case's side conditions,
    which is exactly what [type_Case] carries and what the consumer below has in
    hand; [ptm] is pinned to the predicate's own lambda telescope for the same
    reason.  The sorting of the case's type becomes an OUTPUT, since a prover
    that has the predicate context as a telescope has it anyway
    ([PCUICValidityCase.validity_Case] builds it that way), and the consumer
    stops appealing to validity for something the case's premises already give.
 *)
Definition branch_spine_subst_stmt {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ (ci : case_info) mdecl idecl cdecl c ui args p indices br ps,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_constructor Σ (ci.(ci_ind), c) mdecl idecl cdecl ->
    Σ ;;; Γ |- mkApps (tConstruct ci.(ci_ind) c ui) args
           : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
      typing Σ Γ ci p ps mdecl idecl indices predctx ->
    let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm c cdecl in
    let s := mk_ctx_subst brctxty.1 (List.skipn ci.(ci_npar) args) in
    subslet Σ Γ s brctxty.1
    × (Σ ;;; Γ |- mkApps ptm
                    (indices ++ [mkApps (tConstruct ci.(ci_ind) c ui) args])
                : tSort ps)
    × cumulSpec0 typing Σ Γ Cumul (subst0 s brctxty.2)
        (mkApps ptm (indices ++ [mkApps (tConstruct ci.(ci_ind) c ui) args]))
        (tSort ps).

Section IotaRhs.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Context (branch_spine_subst : branch_spine_subst_stmt Σ).

(** (G2a) of PCUICOpenStatementsCore.v, verbatim. *)
Lemma iota_rhs_typing : IotaRhsStatement Σ.
Proof using wfΣ branch_spine_subst.
  intros Γ ci mdecl idecl c ui args p ps brs br indices.
  intros predctx ptm isdecl hc hret hside hbrs hnth hargs.
  (* the branch's own data, at index [c] of [ind_ctors] *)
  destruct hbrs as [wfbrs brs_ty].
  destruct (All2i_nth_error_r _ _ _ _ _ _ brs_ty hnth)
    as [cdecl [hcdecl hbrdata]].
  cbn in hbrdata.
  destruct hbrdata as [halpha [hwfbrctx [hbody _]]].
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
  (* the spine hypothesis, which now sorts the case's type itself *)
  destruct (branch_spine_subst Γ ci mdecl idecl cdecl c ui args p indices br ps
              (conj isdecl hcdecl) hc hargs halpha hret hside)
    as (hsub & hss & hconv).
  cbn zeta in hsub, hss, hconv.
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


End IotaRhs.

(* ========================================================================== *)
(** * 2. Projection, at the projection's type                                 *)
(* ========================================================================== *)

Section ProjInversion.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** ** The half that is not about the spine: inversion of [tProj].

    Only [type_Proj] and [type_Cumul] can conclude at a [tProj] subject, so
    the declaration, the scrutinee's inductive type and the passage from the
    projection's own type to the ambient one are read off the derivation by a
    plain induction, exactly as [PCUICCumulTyping.inversion_Const_consistent]
    does for [tConst].

    The last component is stated as a RETYPING FUNCTION rather than as a
    [cumulSpec0] derivation.  That is what the client needs, and it is also
    what makes the induction go through without any reflexivity lemma for
    typed conversion: the [type_Proj] case returns the identity, and the
    [type_Cumul] case post-composes one [type_Cumul] step.  Nothing is
    assumed. *)
Lemma inversion_Proj {Γ} {pr : projection} {c T} :
  Σ ;;; Γ |- tProj pr c : T ->
  ∑ u mdecl idecl cdecl pdecl args,
    declared_projection Σ pr mdecl idecl cdecl pdecl
    × (Σ ;;; Γ |- c : mkApps (tInd pr.(proj_ind) u) args)
    × (#|args| = ind_npars mdecl)
    (* The SORT of the projection's instantiated type, which [type_Proj]
       carries (section 120 of TO_REVIEW.md) and which inversion can therefore
       return.  Before the rule was saturated this was not recoverable here:
       it was the residue [ValidityProjStatement], and so the parameter
       subslet and [telescope_chain_app]. *)
    × (∑ s, Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s)
    × (forall t, Σ ;;; Γ |- t : subst0 (c :: List.rev args) pdecl.(proj_type)@[u] ->
                 Σ ;;; Γ |- t : T).
Proof using wfΣ.
  intros H. depind H.
  - eexists _, _, _, _, _, _.
    refine (_, (_, (_, ((_; _), _)))); try eassumption.
    intros t' ht'. exact ht'.
  - specialize (IHtyping1 wfΣ).
    destruct IHtyping1 as (u & mdecl & idecl & cdecl & pdecl & args &
                           hdecl & hc & hlen & hsort & hret).
    eexists _, _, _, _, _, _.
    refine (hdecl, (hc, (hlen, (hsort, _)))).
    intros t' ht'. eapply type_Cumul; [exact (hret _ ht')|..]; eassumption.
Qed.

End ProjInversion.

(** ** What is missing: the type of one argument of a constructor spine.

    This is the whole content of [cumul_proj]'s right-hand side that is not
    the inversion above.  Upstream it is the composition of

      - [PCUICInductiveInversion.Construct_Ind_ind_eq], which reads off the
        typing of [mkApps (tConstruct ind 0 u') args] at
        [mkApps (tInd ind u) args'] that the first [ind_npars mdecl] of [args]
        are the parameters [args'] and that the rest form a [spine_subst] over
        the constructor's argument context;
      - [PCUICInductiveInversion.declared_projection_type] and
        [PCUICInductiveInversion.projection_subslet], which identify
        [pdecl.(proj_type)], instantiated by the scrutinee and the reversed
        parameter spine, with the type the [proj_arg]-th argument has under
        that [spine_subst].

    Neither file is on this branch.  This is a statement about a CONSTRUCTOR
    spine; the [ind_spine_inversion] being proved in [PCUICIndSpine.v] inverts
    a typing at an INDUCTIVE application, which is one ingredient of the first
    item above but not the whole of it, so the two are connected elsewhere. *)
Definition proj_arg_typing_stmt {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ (pr : projection) mdecl idecl cdecl pdecl u u' args args' arg,
    declared_projection Σ pr mdecl idecl cdecl pdecl ->
    Σ ;;; Γ |- mkApps (tConstruct pr.(proj_ind) 0 u') args
           : mkApps (tInd pr.(proj_ind) u) args' ->
    #|args'| = ind_npars mdecl ->
    nth_error args (pr.(proj_npars) + pr.(proj_arg)) = Some arg ->
    Σ ;;; Γ |- arg
           : subst0 (mkApps (tConstruct pr.(proj_ind) 0 u') args :: List.rev args')
               pdecl.(proj_type)@[u].

Section ProjRhs.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (proj_arg_typing : proj_arg_typing_stmt Σ).

(** (G2e) of PCUICOpenStatementsCore.v, verbatim. *)
Lemma proj_rhs_typing : ProjRhsStatement Σ.
Proof using wfΣ proj_arg_typing.
  intros Γ p args u arg T.
  intros hproj hnth.
  destruct (inversion_Proj hproj)
    as (ui & mdecl & idecl & cdecl & pdecl & args' & hdecl & hc & hlen & hret).
  apply hret.
  exact (proj_arg_typing Γ p mdecl idecl cdecl pdecl ui u args args' arg
           hdecl hc hlen hnth).
Qed.

End ProjRhs.

(* ========================================================================== *)
(** * 3. Iota at an irrelevant type                                           *)
(* ========================================================================== *)

(** ** Inversion of [tCase].

    As for [tProj]: only [type_Case] and [type_Cumul] conclude at a [tCase]
    subject, so all of [type_Case]'s premises are read off the derivation by a
    plain induction, and the passage from the type [type_Case] concludes at to
    the ambient one is returned as a retyping function rather than as a
    [cumulSpec0] derivation, which is what makes the induction go through with
    no reflexivity lemma.  Nothing is assumed. *)
Section CaseInversion.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma inversion_Case {Γ ci p c brs T} :
  Σ ;;; Γ |- tCase ci p c brs : T ->
  ∑ indices ps mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl
    × (Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps)
    × (Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices))
    × case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
        typing Σ Γ ci p ps mdecl idecl indices predctx
    × case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
        typing Σ Γ ci p ps mdecl idecl ptm brs
    × (forall t, Σ ;;; Γ |- t : mkApps ptm (indices ++ [c]) -> Σ ;;; Γ |- t : T).
Proof using wfΣ.
  intros H. depind H.
  - eexists _, _, _, _.
    refine (_, (_, (_, (_, (_, _))))); try eassumption.
    intros t' ht'. exact ht'.
  - specialize (IHtyping1 wfΣ).
    destruct IHtyping1 as (indices & ps & mdecl & idecl &
                           isdecl & hret & hc & hside & hbrs & hcum).
    eexists _, _, _, _.
    refine (isdecl, (hret, (hc, (hside, (hbrs, _))))).
    intros t' ht'. eapply type_Cumul; [exact (hcum _ ht')|..]; eassumption.
Qed.

End CaseInversion.

(** ** What is missing.

    Three things, and the first of them is a defect of the FIELD rather than
    of the rule.

    (i) is GONE.  It used to be a CONCLUSION of the field,
    [declared_inductive Σ ci.(ci_ind) mdecl idecl], and it was a defect of the
    field rather than of the rule: [cumul_iota_irrel] carries it and the field
    did not, so the field had to produce it.  Inverting the typing of the
    left-hand side gives [type_Case]'s premises back, but for the [mdecl'] and
    [idecl'] THAT derivation used, and nothing identified those with the
    field's own (the two occur in the field only inside [ptm] and [cbty], and
    the type index of a typing pins neither, since [type_Cumul] can change
    it).  It is a PREMISE now, and free at both call sites: case 21 of
    [PCUICCumulTyping.cumulSpec0_typing] has it as [cumul_iota_irrel]'s own
    premise and [PCUICWhredSR.whred1_sr] has it as [type_Case]'s.  With it,
    [declared_inductive_inj] identifies the two pairs and everything
    [case_branch_typing] supplies for the 0-th branch follows.

    (ii) [Σ ;;; Γ ,,, cbty.1 |- lift0 #|cbty.1| (mkApps ptm (indices ++ [c])) : tSort s].
    The rule's conversion premise is stated at [tSort s], while validity would
    give the case's type at a sort of its own, and [type_Cumul] needs the two
    to be the SAME sort.  This is exactly the left half of [cumulSpec0_typing]
    applied to that conversion premise, so at the point where
    [gaps_iota_irrel_rhs] is used it is an induction hypothesis; the caller may
    well be able to discharge it there.

    (iii) [subslet Σ Γ (mk_ctx_subst cbty.1 (get_proj c)) cbty.1], the real
    content of the rule: the generated projections are well typed, each at the
    type of the branch argument it projects.  That is the content of the
    encoding of projections by [make_projections], and it is where the
    irrelevance premise is spent: each projection is a [tCase] at
    [Irrelevant], typed by [type_Case] with a constant motive.  Nothing on
    this branch types it.

    ** What (iii) needs, now that the rule carries its elimination premise

    The doubt this note used to record is settled and the repair is made:
    [cumul_iota_irrel] and [whred1]'s [wh_iota_irrel] carry
    [forall s', is_allowed_elimination idecl.(ind_kelim) s'], the singleton
    elimination condition, and so does this statement.  Section 132 of
    TO_REVIEW.md.  With it the projections are no longer obviously untypeable,
    and the proof was attempted again.  It does not go through, and what stops
    it is worth naming, because it is not the elimination condition.

    [type_Case] on a generated projection
    [tCase ci_br (mk_predicate _ _ pcontext Tsubst) c [mk_branch bctx (tRel _)]]
    asks for three things beyond what the premises give.

    - [is_allowed_elimination idecl.(ind_kelim) ps'] at the motive's sort.
      This is the new premise, applied at [ps'].  DONE.

    - [case_branch_typing]'s [All2i ... 0 idecl.(ind_ctors) brs] forces
      [#|idecl.(ind_ctors)| = 1], since the generated case has exactly ONE
      branch.  The premises give only [nth_error idecl.(ind_ctors) 0 = Some
      cdecl].

    - [case_side_conditions]'s [elim_relevance : isSortRel ps' ci_br.(ci_relevance)]
      with [ci_br.(ci_relevance) = Irrelevant] forces [ps' = sProp]: the
      PROJECTED FIELD's type must itself be propositional.

    Both of the last two follow from [ind_kelim = IntoAny] through the
    declaration invariants: [check_ind_sorts] asks
    [allowed_eliminations_subset ind_kelim (elim_sort_prop_ind ind_finite cdecls)],
    and [elim_sort_prop_ind] is [IntoAny] only for [[]] or for a single
    [cdecls] entry all of whose sorts are [Sort.is_prop].  But that branch of
    [check_ind_sorts] is guarded by [Sort.to_family idecl.(ind_sort) = fProp],
    and getting THAT from the rule's [is_irrelevant] premise is the problem:
    [is_irrelevant] says the sort of [mkApps (tInd ci.(ci_ind) p.(puinst))
    (p.(pparams) ++ indices)] is irrelevant, and reading [idecl.(ind_sort)]
    off that is inversion of a typing at an applied inductive, which is
    [PCUICIndSpine.telescope_chain_app], the fact the whole projection cluster
    waits on (sections 128 to 130).

    So (iii) is now: the declaration invariants, plus the same inversion.  It
    is no longer a statement one should suspect of being false, which is what
    the previous note said, and it is no longer independent of the rest of the
    branch's debt either. *)
Definition iota_irrel_rhs_stmt {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ (ci : case_info) mdecl idecl cdecl indices c p brs br s,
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
    (Σ ;;; Γ ,,, cbty.1 |- lift0 #|cbty.1| (mkApps ptm (indices ++ [c])) : tSort s)
    × subslet Σ Γ (mk_ctx_subst cbty.1 (get_proj c)) cbty.1.

Section IotaIrrelRhs.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (iota_irrel_rhs : iota_irrel_rhs_stmt Σ).

(** (G2a') of PCUICOpenStatementsCore.v, verbatim. *)
Lemma iota_irrel_rhs_typing : IotaIrrelRhsStatement Σ.
Proof using wfΣ iota_irrel_rhs.
  intros Γ ci mdecl idecl cdecl indices c p brs br s.
  intros predctx ptm ci_br cbty get_proj isdecl helim hcase hirr hcd hbr hconv.
  destruct (iota_irrel_rhs Γ ci mdecl idecl cdecl indices c p brs br s
              isdecl helim hcase hirr hcd hbr hconv) as (hlifted & hsub).
  cbn zeta in hlifted, hsub.
  (* the branch data, recovered from the typing of the left-hand side *)
  destruct (inversion_Case hcase)
    as (indices' & ps & mdecl' & idecl' & isdecl' & _ & _ & _ & hbrs & _).
  cbn zeta in hbrs.
  unshelve epose proof (isdecl'g := declared_inductive_to_gen isdecl'); eauto.
  unshelve epose proof (isdeclg := declared_inductive_to_gen isdecl); eauto.
  destruct (declared_inductive_inj isdecl'g isdeclg) as [<- <-].
  destruct hbrs as [wfbrs brs_ty].
  destruct (All2i_nth_error_r _ _ _ _ _ _ brs_ty hbr) as [cdecl' [hcd' hbrdata]].
  rewrite hcd in hcd'. noconf hcd'.
  cbn in hbrdata. destruct hbrdata as [halpha [hwfbrctx [hbody _]]].
  (* the projection list has exactly the arity [expand_lets] leaves *)
  set (sub := mk_ctx_subst cbty.1 (get_proj c)) in hsub |- *.
  assert (hcs : context_subst cbty.1 (get_proj c) sub).
  { apply mk_ctx_subst_spec.
    rewrite /get_proj List.length_rev make_projections_length. reflexivity. }
  (* [iota_red] is the substitution of that list into the branch body *)
  assert (hiota : iota_red 0 p (get_proj c) br = subst0 sub (bbody br)).
  { rewrite /iota_red skipn_0 -(case_branch_context_eq halpha).
    symmetry. exact (context_subst_subst_expand_lets _ _ _ _ 0 hcs). }
  rewrite hiota.
  (* the body, retyped at the lifted conclusion type *)
  assert (hbody' : Σ ;;; Γ ,,, cbty.1 |- bbody br
                   : lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))).
  { eapply type_Cumul; [exact hbody | exact hlifted |].
    eapply cumul_Sym. exact hconv. }
  assert (hl : #|cbty.1| = #|sub|)
    by (symmetry; exact (subslet_length hsub)).
  epose proof (substitution (Γ := Γ) (Γ' := cbty.1) (Δ := []) (s := sub)
                 hsub) as X.
  cbn in X. specialize (X hbody').
  now rewrite (simpl_subst_k sub _ 0 #|cbty.1| hl) in X.
Qed.

End IotaIrrelRhs.
