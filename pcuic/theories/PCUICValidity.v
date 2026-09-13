(* Distributed under the terms of the MIT license. *)

(** * Validity, as far as this branch reaches.

    Upstream [PCUICValidity.v] proves

      [Theorem validity {Σ} {wfΣ : wf Σ} {Γ t T} : Σ ;;; Γ |- t : T -> isType Σ Γ T]

    by [typing_ind_env].  Five of its sixteen cases rest on files this branch
    deleted along with the untyped conversion relation ([PCUICArities],
    [PCUICSpine], [PCUICInductives], and behind them [PCUICConversion],
    [PCUICConfluence], [Typing/PCUICUnivSubstitutionTyp], ...).  Those five are
    exactly the cases whose conclusion type is read off a global declaration:
    [type_Const], [type_Ind], [type_Construct], [type_Case] and [type_Proj].

    This file proves the other ten cases unconditionally, and states the
    residue as one sub-statement of validity itself,

      [validity_global Σ := forall Γ t T,
         Σ ;;; Γ |- t : T -> head_global t -> isType Σ Γ T]

    ([head_global] holding exactly of [tConst], [tInd], [tConstruct], [tCase],
    [tProj], [tPrim]), so that

      [validity_mod : validity_global Σ -> Σ ;;; Γ |- t : T -> isType Σ Γ T]

    is a theorem about one environment, not a family of them.  The hypothesis
    is not vacuous: it is implied by validity, and it is proved outright here
    for any environment that declares nothing, which gives the unconditional

      [validity_no_decls : declarations Σ.1 = [] ->
                           Σ ;;; Γ |- t : T -> isType Σ Γ T].

    Nothing here is admitted and this file declares no axiom; through weakening
    and substitution it inherits the usual [guard_checking] axioms.

    The two clients named in [PCUICCumulTyping.v], the right halves of
    [cumul_Lambda] and [cumul_LetIn], are closed at the end of the file from
    [validity_mod] and nothing else. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICWeakeningEnv PCUICWeakeningEnvTyp
     PCUICWeakeningTyp PCUICSubstitution PCUICWfUniverses
     PCUICContextConversionTyp.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Derive Signature for typing.

Set Default Goal Selector "!".

Section Validity.
Context {cf : checker_flags}.

(** ** Two inversions that do not need the confluence tower.

    Only [type_Sort] and [type_Cumul] can conclude at a sort subject, and only
    [type_Prod] and [type_Cumul] at a product subject, so a plain induction on
    the derivation suffices.  Upstream gets both from [PCUICInversion.v], which
    on this branch would drag in [PCUICConfluence] and [PCUICConversion]. *)

Lemma inversion_Sort_wf {Σ : global_env_ext} {Γ s T} :
  Σ ;;; Γ |- tSort s : T -> wf_sort Σ s.
Proof.
  intros H. depind H; auto.
Qed.

Lemma isType_Sort_inv {Σ : global_env_ext} {Γ s} :
  isType Σ Γ (tSort s) -> wf_sort Σ s.
Proof.
  intros (_ & u & Hu & _). exact (inversion_Sort_wf Hu).
Qed.

(** The codomain of a well-typed product is sorted, in the extended context.
    This is the fragment of [inversion_Prod] that validity actually uses. *)
Lemma inversion_Prod_codom {Σ : global_env_ext} {Γ na A B T} :
  Σ ;;; Γ |- tProd na A B : T ->
  ∑ s, Σ ;;; Γ ,, vass na A |- B : tSort s.
Proof.
  intros H. depind H.
  - now exists s2.
  - exact IHtyping1.
Qed.

(** The DOMAIN of a well-typed product is sorted.  The same two-case
    induction as [inversion_Prod_codom], reading the domain's sort off the
    sort-pinned judgement [type_Prod] carries; it is what a client that has to
    supply [type_Proj]'s or [type_App]'s sorting premise for a domain needs,
    and PCUICRecordEta.v uses it to type the projections of a record along the
    constructor's own telescope. *)
Lemma inversion_Prod_dom {Σ : global_env_ext} {Γ na A B T} :
  Σ ;;; Γ |- tProd na A B : T ->
  ∑ s, Σ ;;; Γ |- A : tSort s.
Proof.
  intros H. depind H.
  - (* type_Prod: the sort is the one the judgement pins *)
    clear X IHtyping. destruct l as (_ & s & hA & _). cbn in hA. now exists s.
  - (* type_Cumul *) eauto.
Qed.

(** The DECLARATION of a well-typed [tLetIn], in SUBJECT position.  Same
    two-case induction again.  Note this is inversion on the SUBJECT: what is
    not available on this branch is inversion of a typing whose TYPE is a
    [tLetIn], which is what PCUICRecordEta.v's [pt_letin] carries its premises
    for.  The BODY's sort is not here either, and cannot be: [type_LetIn]
    concludes at [tLetIn na b B A], so a sorting of the [tLetIn] is only
    chain-connected to the body's type, never equal to it.  That fact is named
    [letin_sort_inv] in PCUICTelescopeChain.v. *)
Lemma inversion_LetIn_decl {Σ : global_env_ext} {Γ na b B t T} :
  Σ ;;; Γ |- tLetIn na b B t : T ->
  lift_typing typing Σ Γ (j_vdef na b B).
Proof.
  intros H. depind H.
  - clear X IHtyping. exact l.
  - eauto.
Qed.

(** A [tLetIn] whose body is a type can be typed at that body's sort: the
    [cumul_zeta] step turns [type_LetIn]'s [tLetIn na b B (tSort s)] into
    [tSort s].  Used both by validity's [type_LetIn] case and by the
    [cumul_LetIn] client below. *)
Lemma type_LetIn_sort {Σ : global_env_ext} {wfΣ : wf Σ} {Γ na b b_ty T s} :
  lift_typing typing Σ Γ (j_vdef na b b_ty) ->
  Σ ;;; Γ ,, vdef na b b_ty |- T : tSort s ->
  Σ ;;; Γ |- tLetIn na b b_ty T : tSort s.
Proof.
  intros hj hT.
  pose proof (typing_wf_sort wfΣ hT) as wfs.
  pose proof (typing_wf_local hT) as wfΓ'.
  pose proof (All_local_env_tip wfΓ') as [wfΓ _].
  eapply type_Cumul.
  - exact (type_LetIn Σ Γ na b b_ty T (tSort s) hj hT).
  - exact (type_Sort Σ Γ s wfΓ wfs).
  - exact (cumul_zeta typing Σ Γ Cumul na b_ty (tSort s) b (tSort (Sort.super s))
             _ hj (type_Sort Σ (Γ ,, vdef na b b_ty) s wfΓ' wfs)
             (type_Sort Σ (Γ ,, vdef na b b_ty) (Sort.super s) wfΓ'
                (wf_sort_super wfs))).
Qed.

(** ** The obligation this branch cannot discharge.

    Every case of [typing_ind_env] whose conclusion type is read off a global
    declaration stays open: [type_Const], [type_Ind] and [type_Construct] need
    universe-instance substitution for typing (was
    [Typing/PCUICUnivSubstitutionTyp.v]), [type_Case] and [type_Proj] need the
    spine machinery (was [PCUICArities.v], [PCUICSpine.v], [PCUICInductives.v]).
    They are exactly the terms with the following head formers, so the whole
    residue is one statement: validity at those five heads. *)

Definition head_global (t : term) : bool :=
  match t with
  | tConst _ _ | tInd _ _ | tConstruct _ _ _
  | tCase _ _ _ _ | tProj _ _ => true
  | _ => false
  end.

(** A sub-statement of validity itself, so it cannot be a false hypothesis;
    and it is provable outright whenever the environment declares nothing
    (see [validity_global_no_decls]), so it is not a vacuous one either. *)
Definition validity_global (Σ : global_env_ext) : Type :=
  forall Γ t T, Σ ;;; Γ |- t : T -> head_global t -> isType Σ Γ T.

(** ** The five cases, named

    [validity_global] parks the five rules whose conclusion type is read off a
    global declaration.  Naming them one by one instead lets the induction take
    them as arguments, which matters for ONE of them: [type_Proj] can be closed
    from the induction hypothesis at the scrutinee, and a bundle stated over
    arbitrary well typed terms cannot express that.  See [ValidityProjStatement]
    below.

    All five are proved downstream, in PCUICValidityDecl.v, PCUICValidityCtor.v,
    PCUICValidityCase.v and PCUICValidityProj.v; they are stated here so that
    those files conclude at the name rather than at a copy of it. *)

Definition ValidityConstStatement (Σ : global_env_ext) : Type :=
  forall Γ cst u decl,
    wf_local Σ Γ -> declared_constant Σ cst decl ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    isType Σ Γ decl.(cst_type)@[u].

Definition ValidityIndStatement (Σ : global_env_ext) : Type :=
  forall Γ ind u mdecl idecl,
    wf_local Σ Γ -> declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    isType Σ Γ idecl.(ind_type)@[u].

Definition ValidityConstructStatement (Σ : global_env_ext) : Type :=
  forall Γ ind i u mdecl idecl cdecl,
    wf_local Σ Γ -> declared_constructor Σ (ind, i) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    isType Σ Γ (type_of_constructor mdecl cdecl (ind, i) u).

Definition ValidityCaseStatement (Σ : global_env_ext) : Type :=
  forall Γ ci p c brs indices ps mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    wf_local Σ Γ ->
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                         mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                       mdecl idecl ptm brs ->
    isType Σ Γ (mkApps ptm (indices ++ [c])).

(** PROVED, as [PCUICRecordEta.validity_proj_of_telescopes], from the two
    telescope facts about a record constructor's type that (O10) already
    assumes and from validity, which is a theorem: a projection's instantiated
    type is one entry of that telescope, and the walk down it sorts every
    entry.  Nothing assumes this statement any more, and section 129 of
    TO_REVIEW.md records what that bought, namely that the loop of section 128
    through [IndParamsStatement] is gone.  [PCUICValidityFull] keeps a second
    route to it, [validity_proj_of_ind_params], from the parameter subslet.

    The one case that carries an INDUCTION HYPOTHESIS, the fourth premise:
    [isType] of the scrutinee's type.  [typing_ind_env]'s [tProj] case hands
    exactly that over, at exactly this instance, so an induction whose predicate
    is plain [isType] can supply it and the case needs no appeal to validity at
    large.  That is the whole of why this file can stop threading
    [validity_global] through its own statement. *)
Definition ValidityProjStatement (Σ : global_env_ext) : Type :=
  forall Γ p c u mdecl idecl cdecl pdecl args,
    wf_local Σ Γ ->
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
    isType Σ Γ (mkApps (tInd p.(proj_ind) u) args) ->
    #|args| = ind_npars mdecl ->
    isType Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]).

Theorem validity_env_of
  (hConst : forall Σ : global_env_ext, wf Σ -> ValidityConstStatement Σ)
  (hInd : forall Σ : global_env_ext, wf Σ -> ValidityIndStatement Σ)
  (hConstruct : forall Σ : global_env_ext, wf Σ -> ValidityConstructStatement Σ)
  (hCase : forall Σ : global_env_ext, wf Σ -> ValidityCaseStatement Σ) :
  env_prop (fun Σ Γ t T => isType Σ Γ T)
           (fun Σ Γ j => unit)
           (fun Σ Γ => wf_local Σ Γ).
Proof.
  apply typing_ind_env.
  - (* judgements *) intros; exact tt.
  - (* contexts *) intros Σ wfΣ Γ wfΓ _ _. exact wfΓ.

  - (* Rel *)
    intros Σ wfΣ Γ wfΓ n decl hnth _.
    destruct (All_local_env_nth_error wfΓ hnth) as (_ & s & Hs & _).
    eapply isType_lift; eauto.
    1: now apply nth_error_Some_length in hnth.
    now eapply has_sort_isType.

  - (* Sort *)
    intros Σ wfΣ Γ wfΓ u _ hu.
    eapply has_sort_isType with (s := Sort.super (Sort.super u)).
    constructor; auto. now apply wf_sort_super.

  - (* Prod *)
    intros Σ wfΣ Γ wfΓ na t b s1 s2 _ hj _ hb _.
    eapply has_sort_isType with (s := Sort.super (Sort.sort_of_product s1 s2)).
    constructor; auto.
    apply wf_sort_product.
    + exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
    + exact (typing_wf_sort wfΣ hb).

  - (* Lambda *)
    intros Σ wfΣ Γ wfΓ na t b bty _ hj _ hb ihb.
    destruct ihb as (_ & s2 & hbty & _). cbn in hbty.
    eapply has_sort_isType.
    eapply type_Prod; [ exact (lift_sorting_extract hj) | exact hbty ].

  - (* LetIn *)
    intros Σ wfΣ Γ wfΓ na b b_ty b' b'_ty _ hj _ hb' ihb'.
    destruct ihb' as (_ & s & hb'ty & _). cbn in hb'ty.
    eapply has_sort_isType with (s := s).
    exact (type_LetIn_sort hj hb'ty).

  - (* App *)
    intros Σ wfΣ Γ wfΓ t na A B u s _ hprod _ ht _ hu _.
    destruct (inversion_Prod_codom hprod) as [s2 hB].
    eapply has_sort_isType with (s := s2).
    exact (substitution0 hB hu).

  - (* Const, PROVED downstream *)
    intros Σ wfΣ Γ wfΓ cst u decl _ _ hdecl hcu.
    exact (hConst Σ wfΣ Γ cst u decl wfΓ hdecl hcu).

  - (* Ind, PROVED downstream *)
    intros Σ wfΣ Γ wfΓ ind u mdecl idecl isdecl _ _ hcu.
    exact (hInd Σ wfΣ Γ ind u mdecl idecl wfΓ isdecl hcu).

  - (* Construct, PROVED downstream *)
    intros Σ wfΣ Γ wfΓ ind i u mdecl idecl cdecl isdecl _ _ hcu.
    exact (hConstruct Σ wfΣ Γ ind i u mdecl idecl cdecl wfΓ isdecl hcu).

  - (* Case *)
    intros Σ wfΣ Γ wfΓ ci p c brs indices ps mdecl idecl isdecl.
    intros _ _ hnpars hpctx predctx hwfp hcu hwfpctx pret _ _ helim hrel
           hctxinst hc _ hcofin ptm hwfbrs hbrs.
    refine (hCase Σ wfΣ Γ ci p c brs indices ps mdecl idecl wfΓ isdecl pret hc
              _ _).
    + (* case_side_conditions *)
      constructor; try assumption.
      exact (ctx_inst_impl _ _ _ _ _ hctxinst (fun t T ty => fst ty)).
    + (* case_branch_typing *)
      constructor; [ exact hwfbrs |].
      eapply All2i_impl; [ exact hbrs |].
      intros i cdecl br (heq & hwfbr & hbody & hbrty).
      exact (heq, (hwfbr, (fst hbody, fst hbrty))).

  - (* Proj.  The rule CARRIES the typing of its conclusion type, so this case
       is [has_sort_isType] and nothing else.  It used to be the one case that
       needed an induction hypothesis and a named statement of its own,
       [ValidityProjStatement], discharged in PCUICValidityProj.v modulo
       [IndParamsStatement]; [validity_env_of] therefore no longer takes an
       [hProj] argument.  Section 120 of TO_REVIEW.md records the change. *)
    intros Σ wfΣ Γ wfΓ p c u mdecl idecl cdecl pdecl isdecl args sp _ _ hc ihc
           hlen hs ihs.
    now eapply has_sort_isType.

  - (* Fix *)
    intros Σ wfΣ Γ wfΓ mfix n decl types hguard hnth _ hty _ _ _ _.
    refine (isTypeRel_isType _ _ _ _ _). exact (nth_error_all hnth hty).

  - (* CoFix *)
    intros Σ wfΣ Γ wfΓ mfix n decl types hguard hnth _ hty _ _ _ _.
    refine (isTypeRel_isType _ _ _ _ _). exact (nth_error_all hnth hty).

  - (* Cumul *)
    intros Σ wfΣ Γ wfΓ t A B s _ ht _ hB _ _.
    now eapply has_sort_isType with (s := s).
Qed.

(** ** Validity modulo those obligations. *)

Theorem validity_env :
  env_prop (fun Σ Γ t T => validity_global Σ -> isType Σ Γ T)
           (fun Σ Γ j => unit)
           (fun Σ Γ => wf_local Σ Γ).
Proof.
  apply typing_ind_env.
  - (* judgements *) intros; exact tt.
  - (* contexts *) intros Σ wfΣ Γ wfΓ _ _. exact wfΓ.

  - (* Rel *)
    intros Σ wfΣ Γ wfΓ n decl hnth _ _.
    destruct (All_local_env_nth_error wfΓ hnth) as (_ & s & Hs & _).
    eapply isType_lift; eauto.
    1: now apply nth_error_Some_length in hnth.
    now eapply has_sort_isType.

  - (* Sort *)
    intros Σ wfΣ Γ wfΓ u _ hu _.
    eapply has_sort_isType with (s := Sort.super (Sort.super u)).
    constructor; auto. now apply wf_sort_super.

  - (* Prod *)
    intros Σ wfΣ Γ wfΓ na t b s1 s2 _ hj _ hb _ _.
    eapply has_sort_isType with (s := Sort.super (Sort.sort_of_product s1 s2)).
    constructor; auto.
    apply wf_sort_product.
    + exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
    + exact (typing_wf_sort wfΣ hb).

  - (* Lambda *)
    intros Σ wfΣ Γ wfΓ na t b bty _ hj _ hb ihb gv.
    destruct (ihb gv) as (_ & s2 & hbty & _). cbn in hbty.
    eapply has_sort_isType.
    eapply type_Prod; [ exact (lift_sorting_extract hj) | exact hbty ].

  - (* LetIn *)
    intros Σ wfΣ Γ wfΓ na b b_ty b' b'_ty _ hj _ hb' ihb' gv.
    destruct (ihb' gv) as (_ & s & hb'ty & _). cbn in hb'ty.
    eapply has_sort_isType with (s := s).
    exact (type_LetIn_sort hj hb'ty).

  - (* App *)
    intros Σ wfΣ Γ wfΓ t na A B u s _ hprod _ ht _ hu _ _.
    destruct (inversion_Prod_codom hprod) as [s2 hB].
    eapply has_sort_isType with (s := s2).
    exact (substitution0 hB hu).

  - (* Const *)
    intros Σ wfΣ Γ wfΓ cst u decl _ _ hdecl hcu gv.
    exact (gv Γ (tConst cst u) _ (type_Const Σ Γ cst u decl wfΓ hdecl hcu) eq_refl).

  - (* Ind *)
    intros Σ wfΣ Γ wfΓ ind u mdecl idecl isdecl _ _ hcu gv.
    exact (gv Γ (tInd ind u) _ (type_Ind Σ Γ ind u mdecl idecl wfΓ isdecl hcu) eq_refl).

  - (* Construct *)
    intros Σ wfΣ Γ wfΓ ind i u mdecl idecl cdecl isdecl _ _ hcu gv.
    exact (gv Γ (tConstruct ind i u) _
             (type_Construct Σ Γ ind i u mdecl idecl cdecl wfΓ isdecl hcu) eq_refl).

  - (* Case *)
    intros Σ wfΣ Γ wfΓ ci p c brs indices ps mdecl idecl isdecl.
    intros _ _ hnpars hpctx predctx hwfp hcu hwfpctx pret _ _ helim hrel
           hctxinst hc _ hcofin ptm hwfbrs hbrs gv.
    refine (gv Γ (tCase ci p c brs) _ _ eq_refl).
    eapply type_Case; [ exact isdecl | exact pret | exact hc | | ].
    + (* case_side_conditions *)
      constructor; try assumption.
      exact (ctx_inst_impl _ _ _ _ _ hctxinst (fun t T ty => fst ty)).
    + (* case_branch_typing *)
      constructor; [ exact hwfbrs |].
      eapply All2i_impl; [ exact hbrs |].
      intros i cdecl br (heq & hwfbr & hbody & hbrty).
      exact (heq, (hwfbr, (fst hbody, fst hbrty))).

  - (* Proj: the rule carries the typing of its conclusion type, so this case
       no longer goes through [validity_global] either *)
    intros Σ wfΣ Γ wfΓ p c u mdecl idecl cdecl pdecl isdecl args sp _ _ hc _
           hlen hs _ _.
    now eapply has_sort_isType.

  - (* Fix *)
    intros Σ wfΣ Γ wfΓ mfix n decl types hguard hnth _ hty _ _ _ _ _.
    refine (isTypeRel_isType _ _ _ _ _). exact (nth_error_all hnth hty).

  - (* CoFix *)
    intros Σ wfΣ Γ wfΓ mfix n decl types hguard hnth _ hty _ _ _ _ _.
    refine (isTypeRel_isType _ _ _ _ _). exact (nth_error_all hnth hty).

  - (* Cumul *)
    intros Σ wfΣ Γ wfΓ t A B s _ ht _ hB _ _ _.
    now eapply has_sort_isType with (s := s).
Qed.

(** ** Corollaries. *)

Corollary validity_mod {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T} :
  validity_global Σ -> Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof.
  intros gv ht.
  exact (env_prop_typing validity_env _ wfΣ _ _ _ ht gv).
Defined.

(** The sort produced by [validity_mod] is well-formed, which is what the
    [cumul_zeta] re-indexing in [PCUICCumulTyping.v] additionally needs. *)
Corollary validity_sort {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T} :
  validity_global Σ -> Σ ;;; Γ |- t : T ->
  ∑ s, (Σ ;;; Γ |- T : tSort s) × wf_sort Σ s.
Proof.
  intros gv ht.
  destruct (validity_mod gv ht) as (_ & s & hs & _). cbn in hs.
  exists s. split; [ exact hs | exact (typing_wf_sort wfΣ hs) ].
Qed.

(** An environment that declares nothing satisfies every remaining obligation
    vacuously, so for such an environment validity is a theorem outright. *)
Lemma no_global_head_no_decls {Σ : global_env_ext} {Γ t T} :
  declarations Σ.1 = [] -> Σ ;;; Γ |- t : T -> head_global t -> False.
Proof.
  intros hnil ht.
  assert (hc : forall (kn : kername) (d : global_decl),
             In (kn, d) (declarations Σ.1) -> False).
  { intros kn d. rewrite hnil. exact (fun h => h). }
  induction ht; cbn; try discriminate; intros hg.
  all: try (exfalso;
            match goal with
            | H : declared_constant _ _ _ |- _ => exact (hc _ _ H)
            | H : declared_inductive _ _ _ _ |- _ => exact (hc _ _ (proj1 H))
            | H : declared_constructor _ _ _ _ _ |- _ => exact (hc _ _ (proj1 (proj1 H)))
            | H : declared_projection _ _ _ _ _ _ |- _ =>
                exact (hc _ _ (proj1 (proj1 (proj1 H))))
            end).
  exact (IHht1 hnil hc hg).
Qed.

Lemma validity_global_no_decls {Σ : global_env_ext} :
  declarations Σ.1 = [] -> validity_global Σ.
Proof.
  intros hnil Γ t T ht hg.
  now destruct (no_global_head_no_decls hnil ht hg).
Qed.

Theorem validity_no_decls {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T} :
  declarations Σ.1 = [] -> Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof.
  intros hnil. exact (validity_mod (validity_global_no_decls hnil)).
Qed.

End Validity.

(* ========================================================================= *)
(** * The two clients named in [PCUICCumulTyping.v]                          *)
(* ========================================================================= *)

(** The right halves of cases 10 ([cumul_Lambda]) and 12 ([cumul_LetIn]) of
    [PCUICCumulTyping.cumulSpec0_typing] are stated here with exactly the
    premises those cases have, and closed.  Validity enters only through
    [hcod], the typing of the codomain at a sort, which the rules themselves
    do not carry: see [cumul_Lambda_right_validity] and
    [cumul_LetIn_right_validity] below for the versions that obtain [hcod]
    from [validity_mod]. *)

Section Clients.
Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma cumul_Lambda_right {Γ na na' ty ty' codom s s2 t'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na ty s) ->
  cumulSpec0 typing Σ Γ Conv ty ty' (tSort s) ->
  Σ ;;; Γ |- ty : tSort s ->
  Σ ;;; Γ |- ty' : tSort s ->
  Σ ;;; Γ ,, vass na ty |- t' : codom ->
  Σ ;;; Γ ,, vass na ty |- codom : tSort s2 ->
  Σ ;;; Γ |- tLambda na' ty' t' : tProd na ty codom.
Proof.
  intros hna hj hcv hty hty' ht' hcod.
  pose proof (typing_wf_local hty) as wfΓ.
  (* the primed binder judgement, as in case 11 of [PCUICCumulTyping.v] *)
  assert (hj' : lift_typing typing Σ Γ (j_vass_s na' ty' s)).
  { destruct hj as (_ & s0 & _ & e & er). cbn in e. subst s0.
    split; [exact tt|].
    exists s. split; [exact hty'|].
    split; [reflexivity|]. cbn in er |- *. now rewrite -hna. }
  assert (wfΓ' : wf_local Σ (Γ ,, vass na' ty')).
  { exact (All_local_env_snoc (decl := vass na' ty') wfΓ
             (lift_sorting_forget_univ hj')). }
  assert (hctx : cumul_ctx Σ (Γ ,, vass na' ty') (Γ ,, vass na ty)).
  { constructor.
    - exact (cumul_ctx_pb_refl wfΓ).
    - eapply all_decls_alpha_vass; [exact (eq_sym hna)|].
      split; [exact (cumul_Sym typing Σ Γ Cumul ty ty' (tSort s) hcv)|exact hty]. }
  pose proof (context_cumulativity_typing hctx wfΓ' ht') as ht''.
  pose proof (context_cumulativity_typing hctx wfΓ' hcod) as hcod'.
  eapply type_Cumul.
  - exact (type_Lambda Σ Γ na' ty' t' codom (lift_sorting_forget_univ hj') ht'').
  - exact (type_Prod Σ Γ na ty codom s s2 hj hcod).
  - exact (cumul_Prod typing Σ Γ Cumul na' na ty' ty codom codom s s2
             (eq_sym hna) hj'
             (cumul_Sym typing Σ Γ Conv ty ty' (tSort s) hcv)
             (cumul_Refl typing Σ (Γ ,, vass na' ty') Cumul codom (tSort s2) hcod')).
Qed.

Lemma cumul_LetIn_right {Γ na na' t t' ty ty' codom s s2 u'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
  cumulSpec0 typing Σ Γ Conv t t' ty ->
  cumulSpec0 typing Σ Γ Conv ty ty' (tSort s) ->
  Σ ;;; Γ |- t : ty ->
  Σ ;;; Γ |- t' : ty ->
  Σ ;;; Γ |- ty : tSort s ->
  Σ ;;; Γ |- ty' : tSort s ->
  Σ ;;; Γ ,, vdef na t ty |- u' : codom ->
  Σ ;;; Γ ,, vdef na t ty |- codom : tSort s2 ->
  Σ ;;; Γ |- tLetIn na' t' ty' u' : tLetIn na t ty codom.
Proof.
  intros hna hj hcvt hcvty ht ht' hty hty' hu' hcod.
  pose proof (typing_wf_local hty) as wfΓ.
  pose proof (typing_wf_sort wfΣ hcod) as wfs2.
  (* [ty ≤s[Cumul] ty'], the [Cumul] reading of the type premise *)
  pose proof (cumul_Sym typing Σ Γ Cumul ty' ty (tSort s)
                (cumul_Sym typing Σ Γ Conv ty ty' (tSort s) hcvty)) as hcvty_c.
  pose proof (type_Cumul Σ Γ t ty ty' s ht hty' hcvty_c) as ht_ty'.
  pose proof (type_Cumul Σ Γ t' ty ty' s ht' hty' hcvty_c) as ht'_ty'.
  (* [t' ≤s[Conv] t] re-indexed from [ty] to [ty'] *)
  pose proof (cumul_Cumul typing Σ Γ Conv t' t ty ty' s
                (cumul_Sym typing Σ Γ Conv t t' ty hcvt) hty' hcvty_c) as hcvt'.
  assert (hj' : lift_typing typing Σ Γ
                  (Judge (Some t') ty' (Some s) (Some na'.(binder_relevance)))).
  { destruct hj as (_ & s0 & _ & e & er). cbn in e. subst s0.
    split; [exact ht'_ty'|].
    exists s. split; [exact hty'|].
    split; [reflexivity|]. cbn in er |- *. now rewrite -hna. }
  assert (wfΓ' : wf_local Σ (Γ ,, vdef na' t' ty')).
  { exact (All_local_env_snoc (decl := vdef na' t' ty') wfΓ
             (lift_sorting_forget_univ hj')). }
  assert (hctx : cumul_ctx Σ (Γ ,, vdef na' t' ty') (Γ ,, vdef na t ty)).
  { constructor.
    - exact (cumul_ctx_pb_refl wfΓ).
    - eapply all_decls_alpha_vdef; [exact (eq_sym hna)| |].
      + split; [exact hcvt'|exact ht_ty'].
      + split; [exact (cumul_Sym typing Σ Γ Cumul ty ty' (tSort s) hcvty)|exact hty]. }
  pose proof (context_cumulativity_typing hctx wfΓ' hu') as hu''.
  pose proof (context_cumulativity_typing hctx wfΓ' hcod) as hcod'.
  eapply type_Cumul.
  - exact (type_LetIn Σ Γ na' t' ty' u' codom (lift_sorting_forget_univ hj') hu'').
  - exact (type_LetIn_sort (lift_sorting_forget_univ hj) hcod).
  - eapply (cumul_Cumul typing Σ Γ Cumul _ _ (tLetIn na' t' ty' (tSort s2)) (tSort s2)
              (Sort.super s2)).
    + exact (cumul_LetIn typing Σ Γ Cumul na' na t' t ty' ty (tSort s2) s _
               codom codom
               (eq_sym hna) hj' hcvt'
               (cumul_Sym typing Σ Γ Conv ty ty' (tSort s) hcvty)
               (type_Sort Σ (Γ ,, vdef na' t' ty') s2 wfΓ' wfs2)
               (cumul_Refl typing Σ (Γ ,, vdef na' t' ty') Conv codom (tSort s2) hcod')).
    + exact (type_Sort Σ Γ s2 wfΓ wfs2).
    + exact (cumul_zeta typing Σ Γ Cumul na' ty' (tSort s2) t' (tSort (Sort.super s2))
               _ (lift_sorting_forget_univ hj')
               (type_Sort Σ (Γ ,, vdef na' t' ty') s2 wfΓ' wfs2)
               (type_Sort Σ (Γ ,, vdef na' t' ty') (Sort.super s2) wfΓ'
                  (wf_sort_super wfs2))).
Qed.

(** And the same two, with the codomain typing supplied by validity. *)

Corollary cumul_Lambda_right_validity {Γ na na' ty ty' codom s t t'} :
  validity_global Σ ->
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na ty s) ->
  cumulSpec0 typing Σ Γ Conv ty ty' (tSort s) ->
  Σ ;;; Γ |- ty : tSort s ->
  Σ ;;; Γ |- ty' : tSort s ->
  Σ ;;; Γ ,, vass na ty |- t : codom ->
  Σ ;;; Γ ,, vass na ty |- t' : codom ->
  Σ ;;; Γ |- tLambda na' ty' t' : tProd na ty codom.
Proof.
  intros gv hna hj hcv hty hty' ht ht'.
  destruct (validity_mod gv ht) as (_ & s2 & hcod & _). cbn in hcod.
  exact (cumul_Lambda_right hna hj hcv hty hty' ht' hcod).
Qed.

Corollary cumul_LetIn_right_validity {Γ na na' t t' ty ty' codom s u u'} :
  validity_global Σ ->
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
  cumulSpec0 typing Σ Γ Conv t t' ty ->
  cumulSpec0 typing Σ Γ Conv ty ty' (tSort s) ->
  Σ ;;; Γ |- t : ty ->
  Σ ;;; Γ |- t' : ty ->
  Σ ;;; Γ |- ty : tSort s ->
  Σ ;;; Γ |- ty' : tSort s ->
  Σ ;;; Γ ,, vdef na t ty |- u : codom ->
  Σ ;;; Γ ,, vdef na t ty |- u' : codom ->
  Σ ;;; Γ |- tLetIn na' t' ty' u' : tLetIn na t ty codom.
Proof.
  intros gv hna hj hcvt hcvty ht ht' hty hty' hu hu'.
  destruct (validity_mod gv hu) as (_ & s2 & hcod & _). cbn in hcod.
  exact (cumul_LetIn_right hna hj hcvt hcvty ht ht' hty hty' hu' hcod).
Qed.

End Clients.
