(* Distributed under the terms of the MIT license. *)
(** Typing of relevant iota, irrelevant iota, and projection reducts. The
   proofs isolate constructor-spine substitutions, branch-result conversion,
   and projected-field typing as explicit dependencies. Longer notes:
   [proof-commentary.md#pcuiciotatyping]. *)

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

(* Constructor arguments must instantiate the case's branch context, and the
   substituted branch type must convert to the case result type.
   [branch_spine_subst_stmt] packages these facts at the sort supplied by the
   case typing. *)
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
    × cumulSpec0 typing Σ Γ Conv (subst0 s brctxty.2)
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
    rw hbrctx /inst_case_branch_context inst_case_context_assumptions.
    rw List.length_skipn hargs. lia. }
  (* the spine hypothesis, which now sorts the case's type itself *)
  destruct (branch_spine_subst Γ ci mdecl idecl cdecl c ui args p indices br ps
              (conj isdecl hcdecl) hc hargs halpha hret hside)
    as (hsub & hss & hconv).
  cbn zeta in hsub, hss, hconv.
  (* [iota_red] is the substitution of [s] into the branch body *)
  assert (hiota : iota_red ci.(ci_npar) p args br = subst0 s (bbody br)).
  { rw /iota_red -hbrctx.
    symmetry. exact (context_subst_subst_expand_lets _ _ _ _ 0 hcs). }
  rw hiota.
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
    plain induction, exactly as [PCUICCumulTypingCore.inversion_Const_consistent]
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
       carries and which inversion can therefore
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

(** Identify the projected constructor argument's type with the declared
   projection type instantiated by the scrutinee and parameters. This
   requires constructor-spine typing and the declaration's projection
   correspondence. *)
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

(** Typing obligations for irrelevant iota: generated projections must
   instantiate the branch context, and the substituted branch type must agree
   with the case result type. Declaration data is supplied as premises. *)
Definition iota_irrel_rhs_stmt {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ (ci : case_info) mdecl idecl cdecl indices c p brs br,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices) p.(puinst)
                        p.(pcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                        cbty.1 cbty.1) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    (* The declared relevance, as in [iota_irrel_rhs_typing]: it pins
       [ind_sort idecl] to [sProp], without which the emitted matches, each
       tagged [Irrelevant] at a field's type, cannot be typed. *)
    idecl.(ind_relevance) = Irrelevant ->
    (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
    Σ ;;; Γ |- tCase ci p c brs : mkApps ptm (indices ++ [c]) ->
    is_irrelevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    subslet Σ Γ (mk_ctx_subst cbty.1 (get_proj c)) cbty.1.

Section IotaIrrelRhs.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (iota_irrel_rhs : iota_irrel_rhs_stmt Σ).

(** (G2a') Iota at an IRRELEVANT type.  The sorting of the case's result
    type under the branch context is a PREMISE, not part of the obligation:
    in an induction over [cumulSpec0] it is the induction hypothesis on the
    rule's own conversion premise.  Stated here rather than among the open
    obligations, because [iota_irrel_rhs_stmt] is a theorem. *)
Lemma iota_irrel_rhs_typing :
  forall Γ (ci : case_info) mdecl idecl cdecl indices c p brs br s,
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
  let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices)
                      p.(puinst) p.(pcontext)
                      (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                      cbty.1 cbty.1) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Irrelevant ->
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
Proof using wfΣ iota_irrel_rhs.
  intros Γ ci mdecl idecl cdecl indices c p brs br s.
  intros predctx ptm ci_br cbty get_proj isdecl hindrel helim hcase hirr hcd hbr
         hconv hlifted.
  pose proof (hsub := iota_irrel_rhs Γ ci mdecl idecl cdecl indices c p brs br
                        isdecl hindrel helim hcase hirr hcd hbr).
  cbn zeta in hsub.
  (* the branch data, recovered from the typing of the left-hand side *)
  destruct (inversion_Case hcase)
    as (indices' & ps & mdecl' & idecl' & isdecl' & _ & _ & _ & hbrs & _).
  cbn zeta in hbrs.
  unshelve epose proof (isdecl'g := declared_inductive_to_gen isdecl'); eauto.
  unshelve epose proof (isdeclg := declared_inductive_to_gen isdecl); eauto.
  destruct (declared_inductive_inj isdecl'g isdeclg) as [<- <-].
  destruct hbrs as [wfbrs brs_ty].
  destruct (All2i_nth_error_r _ _ _ _ _ _ brs_ty hbr) as [cdecl' [hcd' hbrdata]].
  rw hcd in hcd'. noconf hcd'.
  cbn in hbrdata. destruct hbrdata as [halpha [hwfbrctx [hbody _]]].
  (* the projection list has exactly the arity [expand_lets] leaves *)
  set (sub := mk_ctx_subst cbty.1 (get_proj c)) in hsub |- *.
  assert (hcs : context_subst cbty.1 (get_proj c) sub).
  { apply mk_ctx_subst_spec.
    rw /get_proj List.length_rev make_projections_length. reflexivity. }
  (* [iota_red] is the substitution of that list into the branch body *)
  assert (hiota : iota_red 0 p (get_proj c) br = subst0 sub (bbody br)).
  { rw /iota_red skipn_0 -(case_branch_context_eq halpha).
    symmetry. exact (context_subst_subst_expand_lets _ _ _ _ 0 hcs). }
  rw hiota.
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
  now rw (simpl_subst_k sub _ 0 #|cbty.1| hl) in X.
Qed.

End IotaIrrelRhs.
