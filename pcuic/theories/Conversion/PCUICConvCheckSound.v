(* Formerly Conversion/PCUICAlgoConvSound.v. *)
(** Soundness of legacy algorithmic conversion, proved mutually for all four
   judgments. Weak-head reduction soundness and record-eta reconstruction
   supply the reduction and extensionality cases; section parameters make
   their remaining dependencies explicit. Longer notes:
   [proof-commentary-legacy.md#pcuicalgoconvsound]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICWfUniverses PCUICOpenStatementsCore.
(** [PCUICNormal] first: both it and [PCUICWeakHead] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalCaseRelevance.
From MetaRocq.PCUIC Require Import
     PCUICWeakHead PCUICConvCheck PCUICGlobalEnv PCUICValidity
     PCUICValidityFull
     PCUICRenameTyp
     PCUICValidityProj
     PCUICIndSpine PCUICConvCheckProps.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(* ========================================================================== *)
(** * Adapters for the nested premises                                        *)
(* ========================================================================== *)

Lemma Alli_mapi_rec_All3 {A} {f g h : nat -> A -> term} {Q : term -> term -> term -> Type}
  {n} {l : list A} :
  Alli (fun i x => Q (f i x) (g i x) (h i x)) n l ->
  All3 Q (mapi_rec f l n) (mapi_rec g l n) (mapi_rec h l n).
Proof. induction 1; cbn; constructor; auto. Qed.

(* The beta case must reconcile the lambda's own domain and body type with
   the product type inferred by application. This statement packages the
   inversion, product injectivity, and substitution transport needed for that
   reconciliation. *)
Definition beta_obligation {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ na A b a T,
    Σ ;;; Γ |- tApp (tLambda na A b) a : T ->
    Σ ;;; Γ ⊢ tApp (tLambda na A b) a ≤S[Conv] b {0 := a} : T.

(** Relevant iota reads relevance from the declaration.
   [case_inductive_relevance] rebuilds the semantic certificate at the typing
   derivation's indices; the older transport interface is retained for named
   clients. *)
Definition relevance_indices_independent {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t i u pars ind1 ind2,
    Σ ;;; Γ |- t : mkApps (tInd i u) (pars ++ ind1) ->
    Σ ;;; Γ |- t : mkApps (tInd i u) (pars ++ ind2) ->
    is_relevant typing Σ Γ (mkApps (tInd i u) (pars ++ ind1)) ->
    is_relevant typing Σ Γ (mkApps (tInd i u) (pars ++ ind2)).

(** Transport irrelevance and the branch-type comparison between the inductive
   index spines supplied by a reduction witness and a case typing. The target
   sort is existential because the compared types may change. *)
Definition iota_irrel_indices_independent {cf : checker_flags}
  (Σ : global_env_ext) : Type :=
  forall Γ ci mdecl idecl cdecl p br c ind1 ind2 s,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ ind1) ->
    Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ ind2) ->
    is_irrelevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ ind1)) ->
    cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv
      (lift0 #|cbty.1| (mkApps ptm (ind1 ++ [c]))) cbty.2 (tSort s) ->
    (is_irrelevant typing Σ Γ
       (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ ind2))
     × ∑ s', cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv
               (lift0 #|cbty.1| (mkApps ptm (ind2 ++ [c]))) cbty.2 (tSort s'))%type.

(** The [wh_iota_irrel] case of (O2), factored out.  Two things have to
    happen: the DEEP TEST has to become the declarative conversion
    [cumul_iota_irrel] asks for, which is [DeepTypeComparisonSound], and the
    data's own index list has to be moved onto [type_Case]'s, which is
    [iota_irrel_indices_independent] exactly as before. *)
Lemma cumul_iota_irrel_of_deep {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ}
    (hirrel : iota_irrel_indices_independent Σ)
    (hDeep : DeepTypeComparisonSound Σ)
    {Γ ci p c brs indices ps mdecl idecl}
    (d : irrelevant_case_data Σ Γ ci p c brs) {nl nr} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  normal_form_eqb Σ nl nr = true ->
  Σ ;;; Γ ⊢ tCase ci p c brs ≤S[Conv] ic_reduct d : mkApps ptm (indices ++ [c]).
Proof.
  intros predctx ptm hd hc hret hside hbrs hl hr he.
  pose proof (hd' := hd). pose proof (dd := d.(ic_declared)).
  unshelve eapply declared_inductive_to_gen in hd', dd; tea.
  destruct (declared_inductive_inj hd' dd) as [em ei].
  pose proof (helim := d.(ic_elimination)).
  pose proof (hone := d.(ic_one_constructor)).
  pose proof (honeb := f_equal (fun bs => nth_error bs 0) d.(ic_one_branch)).
  (* the guard [cumul_iota_irrel] asks for, from the deep test *)
  pose proof (hg := hDeep _ _ _ _ _ _ hl hr he).
  unfold ic_left, ic_right, ic_context, case_comparison_left, case_branch_result,
    case_result_type, case_predicate_term in hg.
  unfold ic_reduct, case_branch_result, case_predicate_term.
  rewrite em, ei in hg. rewrite em, ei. rewrite ei in helim, hone.
  (* the declared relevance the rule now asks for, from the data's lookup *)
  assert (hindrel : idecl.(ind_relevance) = Irrelevant).
  { pose proof (e := PCUICNormalCaseRelevance.inductive_relevance_declared
                       (wfΣ := wfΣ) hd).
    pose proof (hrel0 := d.(ic_relevance)).
    rewrite e in hrel0. now noconf hrel0. }
  (* and the move from the data's index list to [type_Case]'s *)
  destruct (hirrel Γ ci mdecl idecl (ic_cdecl d) p (ic_branch d) c
              (ic_indices d) indices (ic_sort d)
              d.(ic_scrutinee) hc d.(ic_irrelevant) hg) as [ii' [s' cc']].
  eapply (cumul_iota_irrel typing Σ Γ Conv ci mdecl idecl (ic_cdecl d) indices c p ps
            brs (ic_branch d) s');
    [exact hd|exact hindrel|exact helim|exact hc|exact ii'|exact hret|exact hside
    |exact hbrs
    |rewrite hone; reflexivity
    |exact honeb
    |exact cc'].
Qed.

(** Inductive-spine inversion supplies instance consistency and typed
   arguments for record-eta reconstruction. Zeta separately uses validity to
   sort the type needed by [cumul_Cumul]. *)
Definition ind_spine_inversion {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ (ind : inductive) univ args mdecl idecl w,
    declared_inductive Σ ind mdecl idecl ->
    Σ ;;; Γ |- w : mkApps (tInd ind univ) args ->
    consistent_instance_ext Σ mdecl.(ind_universes) univ
    × All (fun a => ∑ T, Σ ;;; Γ |- a : T) args.

(** Record eta as a TYPING fact: the record constructor applied to the
    parameters and to all the projections of [w] is again at the record type.
    This is where [#|args| = ind_npars mdecl] and the [on_projections]
    invariant of a record declaration are used, and it needs PCUICInductives.v,
    which is not in the build either. *)
Definition record_eta_typing {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ p mdecl idecl cdecl pdecl univ args w,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = mdecl.(ind_npars) ->
    Σ ;;; Γ |- w : mkApps (tInd p.(proj_ind) univ) args ->
    Σ ;;; Γ |- mkApps (tConstruct p.(proj_ind) 0 univ)
          (args ++ mapi (fun i (_ : projection_body) =>
                      tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) w)
                    idecl.(ind_projs))
      : mkApps (tInd p.(proj_ind) univ) args.

(** Read the record constructor's telescope as a declarative conversion spine,
   ending at the record type. Parameter typings and pairwise projection
   comparisons provide its arguments at the types fixed by the declaration. *)
Definition record_eta_ctor_spine {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ p mdecl idecl cdecl pdecl univ args t u,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = mdecl.(ind_npars) ->
    Σ ;;; Γ |- t : mkApps (tInd p.(proj_ind) univ) args ->
    Σ ;;; Γ |- u : mkApps (tInd p.(proj_ind) univ) args ->
    Alli (fun i pd =>
            cumulSpec0 typing Σ Γ Conv
              (tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t)
              (tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u)
              (subst0 (t :: List.rev args) pd.(proj_type)@[univ]))
         0 idecl.(ind_projs) ->
    conv_spine (fun Δ x y A => cumulSpec0 typing Σ Δ Conv x y A) (typing Σ) Γ
      (type_of_constructor mdecl cdecl (p.(proj_ind), 0) univ)
      (args ++ mapi (fun i (_ : projection_body) =>
                  tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t)
                idecl.(ind_projs))
      (args ++ mapi (fun i (_ : projection_body) =>
                  tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u)
                idecl.(ind_projs))
      (mkApps (tInd p.(proj_ind) univ) args).

(* ========================================================================== *)
(** * Two shape adapters for (O2)                                             *)
(* ========================================================================== *)

(** Every term of a [ctx_inst] instance has a type.  Used for the parameters
    of a case predicate, which [cumul_Case] compares to themselves and
    [type_Case] supplies only through [ctx_inst]. *)
Lemma ctx_inst_typed {cf : checker_flags} {Σ : global_env_ext} {Γ inst Δ} :
  ctx_inst (typing Σ) Γ inst Δ -> All (fun a => ∑ T, Σ ;;; Γ |- a : T) inst.
Proof.
  induction 1.
  - constructor.
  - constructor; [now exists t|assumption].
  - assumption.
Qed.

(** [cumul_Case]'s [All3] premises are indexed by a list of TYPES that no
    typing premise names; the list is built here from the per-element
    existentials. *)
Lemma All_sigma_All3 {A B} {R : A -> A -> B -> Type} {l} :
  All (fun x => ∑ y, R x x y) l -> ∑ ys, All3 R l l ys.
Proof.
  induction 1 as [|x l0 hx al IH].
  - exists []. constructor.
  - destruct hx as [y hy]. destruct IH as [ys IH].
    exists (y :: ys). now constructor.
Qed.

(** The [wh_fix] case of (O2), and the point of [cumul_fix]'s relevance
    premise being about the STRUCTURAL ARGUMENT.  Relevance of the type of the
    fixpoint application, which under induction on typing is the ambient type
    index, would have to be bridged with relevance of a possibly different
    type of the same term, and that is uniqueness of types.  Both rules speak
    of the same type, the argument's, so the case is six lines. *)
Lemma whred1_cumulSpec_fix {cf : checker_flags} (Σ : global_env_ext)
  Γ mfix idx args a narg fn Targ A :
  Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a : A ->
  unfold_fix mfix idx = Some (narg, fn) ->
  #|args| = narg ->
  isConstruct_app a = true ->
  Σ ;;; Γ |- a : Targ ->
  is_relevant typing Σ Γ Targ ->
  Σ ;;; Γ ⊢ tApp (mkApps (tFix mfix idx) args) a ≤S[Conv]
            mkApps fn (args ++ [a]) : A.
Proof.
  intros hty hu hlen hc harg hrel.
  assert (hle : #|args| <= narg) by lia.
  assert (hnth : nth_error (args ++ [a]) narg = Some a).
  { rewrite nth_error_app2; [|exact hle].
    rewrite hlen. rewrite Nat.sub_diag. reflexivity. }
  assert (e : tApp (mkApps (tFix mfix idx) args) a
              = mkApps (tFix mfix idx) (args ++ [a])).
  { rewrite mkApps_app. reflexivity. }
  rewrite e. rewrite e in hty.
  eapply cumul_fix; try eassumption.
  unfold is_constructor. rewrite hnth. exact hc.
Qed.

(** Induct on typing to align each reduction rule with its declarative
   counterpart. Congruences use recursive soundness, and [type_Cumul]
   transports the result to the ambient type index. *)
Lemma whred1_cumulSpec_gen {cf : checker_flags} Σ Γ t A :
  Σ ;;; Γ |- t : A ->
  wf Σ -> beta_obligation Σ ->
  iota_irrel_indices_independent Σ -> DeepTypeComparisonSound Σ ->
  CoFixCaseRhsStatement Σ ->
  forall v, whred1 Σ Γ t v -> Σ ;;; Γ ⊢ t ≤S[Conv] v : A.
Proof.
  intro ht. revert Σ Γ t A ht.
  refine (typing_rect _ (fun Σ Γ t A _ =>
    wf Σ -> beta_obligation Σ ->
    iota_irrel_indices_independent Σ -> DeepTypeComparisonSound Σ ->
    CoFixCaseRhsStatement Σ ->
    forall v, whred1 Σ Γ t v -> Σ ;;; Γ ⊢ t ≤S[Conv] v : A)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _).

  (* --- type_Rel: [wh_rel] ------------------------------------------------ *)
  - intros Σ Γ n decl wfΓ _ hnth wfΣ hbeta hirrel hDeep hcofix v r.
    depelim r.
    rewrite hnth in e. cbn in e. noconf e.
    exact (cumul_rel typing Σ Γ Conv n body decl wfΓ hnth H).

  (* --- type_Sort: does not step ------------------------------------------ *)
  - intros Σ Γ s wfΓ _ ws wfΣ hbeta hirrel hDeep hcofix v r. depelim r.

  (* --- type_Prod: does not step ------------------------------------------ *)
  - intros Σ Γ na A B s1 s2 hj _ hB _ wfΣ hbeta hirrel hDeep hcofix v r. depelim r.

  (* --- type_Lambda: does not step ---------------------------------------- *)
  - intros Σ Γ na A b B hj _ hbody _ wfΣ hbeta hirrel hDeep hcofix v r. depelim r.

  (* --- type_LetIn: [wh_zeta], the one case that needs validity ----------- *)
  - intros Σ Γ na b B t0 A hj _ hbody IHbody wfΣ hbeta hirrel hDeep hcofix v r.
    pose proof (gv := validity_global_of (wfΣ := wfΣ)).
    depelim r.
    (* [cumul_zeta] concludes at [A {0 := b}] and [type_LetIn] at
       [tLetIn na b B A]; validity of the body's type in the extended context
       is what lets [cumul_Cumul] move between them, in both directions. *)
    destruct (validity_mod gv hbody) as (_ & s & hA0 & _). cbn in hA0.
    eapply cumul_Cumul with (A := A {0 := b}) (s := s).
    + exact (cumul_zeta typing Σ Γ Conv na B t0 b A _ hj hbody hA0).
    + exact (type_LetIn_sort hj hA0).
    + exact (cumul_Sym typing Σ Γ _ (tLetIn na b B A) (A {0 := b}) (tSort s)
               (cumul_zeta typing Σ Γ Conv na B A b (tSort s) _ hj hA0
                  (type_Sort Σ (Γ ,, vdef na b B) s (typing_wf_local hA0)
                     (typing_wf_sort wfΣ hA0)))).

  (* --- type_App: [wh_beta], [wh_fix], [wh_fix_arg], [wh_app] ------------- *)
  - intros Σ Γ f na A B s a hprod IHprod hf IHf ha IHa wfΣ hbeta hirrel hDeep hcofix v r.
    depelim r.
    + (* wh_beta: parked, see [beta_obligation] *)
      exact (hbeta Γ na0 A0 b a (B {0 := a})
               (type_App Σ Γ (tLambda na0 A0 b) na A B s a hprod hf ha)).
    + (* wh_fix *)
      eapply whred1_cumulSpec_fix; try eassumption.
      exact (type_App Σ Γ _ na A B s a hprod hf ha).
    + (* wh_fix_arg: the step is in the argument *)
      eapply cumul_App; [exact hprod| |].
      * exact (cumul_Refl typing Σ Γ Conv _ _ hf).
      * exact (IHa wfΣ hbeta hirrel hDeep hcofix _ r).
    + (* wh_app: the step is in the head *)
      eapply cumul_App; [exact hprod| |].
      * exact (IHf wfΣ hbeta hirrel hDeep hcofix _ r).
      * exact (cumul_Refl typing Σ Γ Conv _ _ ha).

  (* --- type_Const: [wh_delta] -------------------------------------------- *)
  - intros Σ Γ cst u decl wfΓ _ hd hc wfΣ hbeta hirrel hDeep hcofix v r.
    depelim r.
    assert (edecl : decl0 = decl).
    { pose proof hd as hd'. pose proof d as d'.
      unshelve eapply declared_constant_to_gen in hd', d'; tea.
      exact (declared_constant_inj _ _ d' hd'). }
    subst decl0.
    exact (cumul_delta typing Σ Γ Conv cst decl body hd u
             (type_Const Σ Γ cst u decl wfΓ hd hc) e).

  (* --- type_Ind: does not step ------------------------------------------- *)
  - intros Σ Γ ind u mdecl idecl wfΓ _ hd hc wfΣ hbeta hirrel hDeep hcofix v r. depelim r.

  (* --- type_Construct: does not step ------------------------------------- *)
  - intros Σ Γ ind i u mdecl idecl cdecl wfΓ _ hd hc wfΣ hbeta hirrel hDeep hcofix v r. depelim r.

  (* --- type_Case: [wh_iota], [wh_cofix_case], [wh_case] ------------------ *)
  - intros Σ Γ ci p c brs indices ps mdecl idecl predctx ptm hd hret _ hc IHc
      hside _ hbrs wfΣ hbeta hirrel hDeep hcofix v r.
    pose proof hside as hside'. destruct hside' as [eq_npars wf_pred cons wf_pctx
      conv_pctx allowed_elim elim_relevance ind_inst not_cofinite].
    pose proof hbrs as hbrs'. destruct hbrs' as [wf_brs brs_ty].
    depelim r.
    + (* wh_iota.  The rule reads relevance off the DECLARATION, and the
         certificate [cumul_iota_rel] wants is rebuilt at [type_Case]'s own
         indices from its typed parameter and index spine.  That is what used
         to need [relevance_indices_independent]: carrying the certificate in
         the rule pinned it to the indices the RULE chose. *)
      (* [wh_iota] carries the declared relevance; the rule now asks for it
         as an equation on [idecl]. *)
      assert (hindrel : idecl.(ind_relevance) = Relevant).
      { match goal with H : inductive_relevance _ _ = Some Relevant |- _ =>
          rewrite (PCUICNormalCaseRelevance.inductive_relevance_declared
                     (wfΣ := wfΣ) hd) in H; now noconf H end. }
      eapply cumul_iota_rel; try eassumption.
      destruct (case_inductive_relevance (wfΣ := wfΣ) Relevant hd
                  (typing_wf_local hc) hside ltac:(eassumption))
        as (ss & hss & hsr).
      exists ss. exact (hss, hsr).
    + (* wh_iota_irrel.  The rule's guard is now the deep test, so the
         conversion [cumul_iota_irrel] wants comes from
         [DeepTypeComparisonSound] rather than from the rule itself.  The rest
         is as before: [declared_inductive_inj] identifies the data's
         declarations with [type_Case]'s, and
         [iota_irrel_indices_independent] moves the irrelevance and the
         conversion onto [type_Case]'s index list. *)
      exact (cumul_iota_irrel_of_deep hirrel hDeep d hd hc hret hside hbrs d0 d1 e).
    + (* wh_cofix_case.  The rule now carries the reduct's typing too, which
         is exactly [CoFixCaseRhsStatement] at this one instance. *)
      pose proof (hredex := type_Case Σ Γ ci p _ brs indices ps mdecl idecl
                             hd hret hc hside hbrs).
      eapply cumul_cofix_case; [exact hredex| |eassumption].
      eapply hcofix; [exact hredex|eassumption].
    + (* wh_case: the step is in the scrutinee.  [cumul_Case] compares the
         predicate and the branches too, so both have to be built reflexively
         out of the typing premises. *)
      (* the reflexive walk along the declared telescope, out of the same
         [ctx_inst] the side conditions carry *)
      pose proof hside as [_ _ _ _ _ _ _ _ _ _ eidx].
      pose proof (hpty := cumul_ctx_inst_of_ctx_inst
                    (f := id) (g := id)
                    (H := fun Ξ => Ξ) (H1 := fun Ξ => Ξ)
                    (Q := fun Δ t u A => Σ ;;; Δ ⊢ t ≤S[Conv] u : A)
                    ind_inst
                    (fun t T hT => cumul_Refl typing Σ Γ Conv t T hT)
                    eq_refl
                    (fun d Ξ => f_equal (fun x => x :: Ξ) (eq_sym (map_decl_id d)))
                    (fun a Ξ => eq_refl)).
      rewrite !map_id in hpty. rewrite <- eidx in hpty.
      assert (hbr : ∑ typs,
                 cumul_branches (fun Δ x y B => Σ ;;; Δ ⊢ x ≤S[Conv] y : B) Γ p brs brs typs).
      { apply All_sigma_All3.
        refine (All2i_All_right brs_ty _).
        intros i cdecl br H.
        destruct H as [hctx [wfl [hbody hbty]]].
        exists (case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl).2.
        split; [reflexivity|].
        (* [case_branch_typing] states the branch context as
           [case_branch_context], [cumul_branch] as [inst_case_branch_context];
           they are equal, by [case_branch_context_eq]. *)
        assert (eqctx : Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl).1
                        = Γ ,,, inst_case_branch_context p br).
        { f_equal. exact (case_branch_context_eq hctx). }
        rewrite <- eqctx. now apply cumul_Refl. }
      destruct hbr as [btyps hbtyps].
      eapply cumul_Case with (mdecl := mdecl) (idecl := idecl) (indices := indices)
        (indices' := indices) (ps := ps) (ps' := ps)
        (typs := btyps).
      * exact hd.
      * exact hret.
      * exact hside.
      * exact hbrs.
      (* [wh_case] steps the SCRUTINEE, so the predicate and the branches are
         unchanged and the three mirror premises at [p'] are the unprimed ones
         verbatim. *)
      * exact hret.
      * exact hside.
      * exact hbrs.
      * repeat split.
        -- exact hpty.
        -- reflexivity.
        -- reflexivity.
        -- (* the same mismatch of context spellings, for the predicate *)
           assert (eqp : Γ ,,, predctx = Γ ,,, inst_case_predicate_context p).
           { f_equal. exact (case_predicate_context_eq conv_pctx). }
           rewrite <- eqp. now apply cumul_Refl.
      * exact (IHc wfΣ hbeta hirrel hDeep hcofix _ r).
      * exact hbtyps.

  (* --- type_Proj: [wh_cofix_proj], [wh_proj], [wh_proj_c] ---------------- *)
  - intros Σ Γ p c u mdecl idecl cdecl pdecl args sp hd hc IHc hlen hsp ihsp
      wfΣ hbeta hirrel hDeep hcofix v r.
    depelim r.
    + (* wh_cofix_proj *)
      eapply cumul_cofix_proj; [|eassumption].
      exact (type_Proj Σ Γ p _ u mdecl idecl cdecl pdecl args sp hd hc hlen hsp).
    + (* wh_proj *)
      eapply cumul_proj; [|eassumption].
      exact (type_Proj Σ Γ p _ u mdecl idecl cdecl pdecl args sp hd hc hlen hsp).
    + (* wh_proj_c.  Both [type_Proj] and [cumul_Proj] carry the sort of the
         projection's instantiated type, so the rule's own premise serves. *)
      eapply cumul_Proj; [exact hd|exact hlen|exact hsp|].
      exact (IHc wfΣ hbeta hirrel hDeep hcofix _ r).

  (* --- type_Fix: does not step (the redex is [tApp], see [wh_fix]) ------- *)
  - intros Σ Γ mfix n decl wfΓ _ hg hnth hty _ hbod _ hwf wfΣ hbeta hirrel hDeep hcofix v r.
    depelim r.

  (* --- type_CoFix: does not step ----------------------------------------- *)
  - intros Σ Γ mfix n decl wfΓ _ hg hnth hty _ hbod _ hwf wfΣ hbeta hirrel hDeep hcofix v r.
    depelim r.

  (* --- type_Cumul: the re-indexing the whole induction is for ------------ *)
  - intros Σ Γ t0 A B s ht IHt hB IHB hcum wfΣ hbeta hirrel hDeep hcofix v r.
    exact (cumul_Cumul typing Σ Γ Conv t0 v A B s
             (IHt wfΣ hbeta hirrel hDeep hcofix v r) hB hcum).
Qed.

Section Easy.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Zeta preserves the type of a let, including subsequent conversions. *)
Lemma typed_zeta {Γ na b B u T} :
  typing Σ Γ (tLetIn na b B u) T ->
  cumulSpec0 typing Σ Γ Conv (tLetIn na b B u) (u {0 := b}) T.
Proof using wfΣ.
  intro h. remember (tLetIn na b B u) as t eqn:e in h.
  revert na b B u e.
  induction h; intros na0 b0 B0 u0 eqlet; noconf eqlet.
  - destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) h)
      as (_ & s & hA & _). cbn in hA.
    eapply cumul_Cumul with (A := A {0 := b}) (s := s).
    + eapply cumul_zeta; eassumption.
    + exact (type_LetIn_sort l hA).
    + exact (cumul_Sym typing Σ Γ Conv _ _ (tSort s)
        (cumul_zeta typing Σ Γ Conv na B A b (tSort s) (Sort.super s) l hA
          (type_Sort Σ _ s (typing_wf_local hA) (typing_wf_sort wfΣ hA)))).
  - eapply cumul_Cumul; [apply IHh1; [exact wfΣ|reflexivity]|exact h2|exact c].
Qed.

(** Instantiate soundness for the weak-head strategy. The remaining
   dependencies are explicit below; validity for zeta is supplied by
   [PCUICValidityFull.validity_global_of]. *)
Context (hbeta : beta_obligation Σ)
        (hirrel : iota_irrel_indices_independent Σ)
        (** [wh_iota_irrel] guards on the deep test, [cumul_iota_irrel] on a
            declarative conversion; this is what maps one onto the other. *)
        (hDeep : DeepTypeComparisonSound Σ)
        (** [cumul_cofix_case] carries the reduct's typing, so building one
            asks for it here rather than in [cumul_typing]. *)
        (hcofix : CoFixCaseRhsStatement Σ).

Lemma whred1_cumulSpec : Whred1CumulSpecAtStatement Σ.
Proof.
  intros Γ t u A ht r.
  exact (whred1_cumulSpec_gen Σ Γ t A ht wfΣ hbeta hirrel hDeep hcofix u r).
Qed.

Lemma spec_conv_pb Γ pb t u A :
  Σ ;;; Γ ⊢ t ≤S[Conv] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.
Proof. intro h. now apply cumul_Sym, cumul_Sym. Qed.

Lemma spec_sym_pb Γ pb t u A :
  Σ ;;; Γ ⊢ t ≤S[Conv] u : A -> Σ ;;; Γ ⊢ u ≤S[pb] t : A.
Proof. intro h. now apply cumul_Sym. Qed.

Lemma red_typed_spec Γ A t u :
  red_typed_check typing Σ Γ A t u -> Σ ;;; Γ ⊢ t ≤S[Conv] u : A.
Proof.
  induction 1 as [t ht|t v w ht r _ IH].
  - now apply cumul_Refl.
  - eapply cumul_Trans; [exact (typing_closed_context ht)| |exact IH].
    eapply whred1_cumulSpec; eassumption.
Qed.

(** Expand spine conversion into application congruence steps. *)
Lemma cumul_spine_App {Γ pb T args args' T'} :
  conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤S[Conv] v : A) (typing Σ) Γ
    T args args' T' ->
  forall h h', Σ ;;; Γ ⊢ h ≤S[pb] h' : T ->
  Σ ;;; Γ ⊢ mkApps h args ≤S[pb] mkApps h' args' : T'.
Proof using wfΣ.
  intro sp. induction sp as [T|na A B a a' args args' T s hs r sp ih|
    na b B U args args' T s hz hs sp ih];
    intros h h' hhd.
  - exact hhd.
  - cbn [mkApps]. apply ih. eapply cumul_App; eassumption.
  - apply ih. eapply cumul_Cumul; [exact hhd|exact hs|].
    exact (typed_zeta hz).
Qed.

Context (hIndSpine : ind_spine_inversion Σ)
        (hRecordEta : record_eta_typing Σ)
        (hCtorSpine : record_eta_ctor_spine Σ).

(* Turn pairwise projection comparisons into conversion of reconstructed
   record values. The constructor telescope fixes the argument types; spine
   inversion supplies the parameter typings and consistency, and record-eta
   typing supplies the result type. *)
Lemma record_eta_spine Γ p mdecl idecl cdecl pdecl univ args t :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- t : mkApps (tInd p.(proj_ind) univ) args ->
  consistent_instance_ext Σ mdecl.(ind_universes) univ
  × (Σ ;;; Γ |- mkApps (tConstruct p.(proj_ind) 0 univ)
        (args ++ mapi (fun i (_ : projection_body) =>
                    tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t)
                  idecl.(ind_projs))
      : mkApps (tInd p.(proj_ind) univ) args).
(* [Proof using] pins the section variables this proof depends on, so that
   (O10) does not silently pick up the three hypotheses (O2) is parked on. *)
Proof using wfΣ hIndSpine hRecordEta.
  intros hd hlen ht.
  destruct (hIndSpine Γ p.(proj_ind) univ args mdecl idecl t
              (proj1 (proj1 hd)) ht) as [hcu hall].
  split; [exact hcu|].
  exact (hRecordEta Γ p mdecl idecl cdecl pdecl univ args t hd hlen ht).
Qed.

Lemma cumul_eta_record_pairwise Γ pb t u p mdecl idecl cdecl pdecl univ args :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- t : mkApps (tInd p.(proj_ind) univ) args ->
  Σ ;;; Γ |- u : mkApps (tInd p.(proj_ind) univ) args ->
  Alli (fun i pd =>
          Σ ;;; Γ ⊢ tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t
               ≤S[Conv] tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u
               : subst0 (t :: List.rev args) pd.(proj_type)@[univ])
       0 idecl.(ind_projs) ->
  Σ ;;; Γ ⊢ t ≤S[pb] u : mkApps (tInd p.(proj_ind) univ) args.
Proof using wfΣ hIndSpine hRecordEta hCtorSpine.
  intros hd hlen ht hu hproj.
  destruct (record_eta_spine _ _ _ _ _ _ _ _ _ hd hlen ht) as (hcu & hct).
  eapply cumul_η_record; try eassumption.
  cbn.
  (* [cumul_Construct] is bare now, so the spine is a chain of [cumul_App]s
     built by [cumul_spine_App] out of [hCtorSpine]. *)
  eapply cumul_spine_App.
  - exact (hCtorSpine Γ p mdecl idecl cdecl pdecl univ args t u hd hlen ht hu hproj).
  - eapply cumul_Construct.
    + exact (typing_wf_local ht).
    + exact (proj1 hd).
    + exact hcu.
    + exact hcu.
    + reflexivity.
Qed.

(** (O3), over all four judgements at once.  [conv_mutrect] is the combined
    scheme of PCUICConvCheck.v; the four motives are the same, so the one
    script below discharges the checking layers and the neutral layers
    together, and the neutral-layer form of (O3) comes out as a projection
    rather than as a second copy of the proof. *)
Lemma algo_impl_spec_all (hO14 : @ConvTypeIndependenceStatement cf) Γ pb :
  (forall t u A, Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ≤D[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~N[pb] u ▹ A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~W[pb] u ▹ A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A).
Proof.
  revert Γ pb.
  apply (conv_mutrect cf typing Σ
    (fun Γ pb t u A _ => Σ ;;; Γ ⊢ t ≤S[pb] u : A)
    (fun Γ pb t u A _ => Σ ;;; Γ ⊢ t ≤S[pb] u : A)
    (fun Γ pb t u A _ => Σ ;;; Γ ⊢ t ≤S[pb] u : A)
    (fun Γ pb t u A _ => Σ ;;; Γ ⊢ t ≤S[pb] u : A)).

  (* --- cc_red --------------------------------------------------------- *)
  1:{ intros Γ' pb' t' u' A' B t'' u'' s hA rA hB rt wt ru wu c IH.
      pose proof (typing_closed_context hA) as h.
      eapply cumul_Cumul with (A := B) (s := s).
      1:{ eapply cumul_Trans;
            [exact h|now apply spec_conv_pb, red_typed_spec, rt|].
          eapply cumul_Trans; [exact h|exact IH|].
          now apply spec_sym_pb, red_typed_spec, ru. }
      1: exact hA.
      1: now apply spec_sym_pb, red_typed_spec, rA. }

  (* --- cnw_red.  The last goal of the combined scheme. ------------------ *)
  19:{ intros Γ' pb' t' u' A' B s c IH hA rA hB.
       eapply cumul_Cumul with (A := A') (s := s).
       1: now apply spec_conv_pb.
       1: (eapply red_typed_target; eassumption).
       1: now apply spec_conv_pb, red_typed_spec. }


  (* --- cd_ne: [ne-ins].  The comparison is at [M] and the conclusion at
         [A'], and the rule relates them by nothing, so moving between them is
         (O14), principality of the inferred type of a neutral. ------------- *)
  1:{ intros Γ' pb' t' u' A' M ht hu hne hnt hnu c IH.
      apply spec_conv_pb. exact (hO14 Σ Γ' t' u' M A' wfΣ hnt IH ht). }

  (* --- cd_ne_type: [ne-ins] at a sort.  Same shape as [cd_ne], so the
         same (O14) moves the comparison from [M] to the sort. ----------- *)
  1:{ intros Γ' pb' t' u' s M ht hu hnt hnu c IH.
      apply spec_conv_pb. exact (hO14 Σ Γ' t' u' M (tSort s) wfΣ hnt IH ht). }

  (* --- cd_ne_ind: [ℕ-ins] generalised; same shape again -------------- *)
  1:{ intros Γ' pb' t' u' i univ args M ht hu hnt hnu c IH.
      apply spec_conv_pb.
      exact (hO14 Σ Γ' t' u' M (mkApps (tInd i univ) args) wfΣ hnt IH ht). }

  (* --- cd_PI ---------------------------------------------------------- *)
  1:{ intros Γ' pb' t' u' A' ht hu hi. now eapply cumul_PI. }

  (* --- cd_eta_fun ----------------------------------------------------- *)
  1:{ intros Γ' pb' na t' u' A' B hj ht hu wt wu c IH. now eapply cumul_η_fun. }

  (* --- cd_eta_record -------------------------------------------------- *)
  1:{ intros Γ' pb' t' u' p mdecl idecl cdecl pdecl univ args hd ind nargs
        hlen ht hu wt wu a IHa.
      eapply cumul_eta_record_pairwise; try eassumption.
      eapply Alli_all_impl; [exact IHa|]. intros i x r H. exact H. }

  (* --- cd_Sort -------------------------------------------------------- *)
  1:{ intros Γ' pb' s s' S wfΓ ws ws' wS cs cS.
      (* [cumul_Sort] concludes at the pinned [tSort (Sort.super s')]; the
         universe bound carried by [cd_Sort] is exactly what moves it to
         [tSort S], by [cumul_Cumul] over a second [cumul_Sort]. *)
      eapply cumul_Cumul with (A := tSort (Sort.super s')) (s := Sort.super S).
      - now apply cumul_Sort.
      - now apply type_Sort.
      - apply cumul_Sort; tas. now apply wf_sort_super. }

  (* --- cd_Prod -------------------------------------------------------- *)
  1:{ intros Γ' pb' na na' a a' b b' s1 s2 S hna hj hj' wP wS cS ca IHa cb IHb.
      (* Same move as [cd_Sort]: [cumul_Prod] concludes at the pinned
         [tSort (Sort.sort_of_product s1 s2)], and the universe bound carried
         by the rule takes it to [tSort S]. *)
      assert (wfΓ' : wf_local Σ Γ') by exact (typing_wf_local ((hj.2).π2).1).
      eapply cumul_Cumul with (A := tSort (Sort.sort_of_product s1 s2))
                              (s := Sort.super S).
      - now eapply cumul_Prod.
      - now apply type_Sort.
      - apply cumul_Sort; tas. }

  (* --- cd_Ind.  Not a one-to-one map: [cumul_Ind] gives the bare head at
         the declared arity, and the spine is unfolded into a chain of
         [cumul_App]s by [cumul_spine_App]. -------------------------------- *)
  1:{ intros Γ' pb' i u0 u' s S args args' mdecl idecl wfΓ hd hc hc' hu sp IHsp
        ws wS cS ht ht'.
      (* the chain lands at the arity's own sort; the rule's universe bound
         moves it to [tSort S], by [cumul_Cumul] over [cumul_Sort], which is
         the move [cd_Sort]'s case makes for the same reason *)
      assert (wfΓ' : wf_local Σ Γ') by exact wfΓ.
      eapply cumul_Cumul with (A := tSort s) (s := Sort.super S).
      - eapply cumul_spine_App.
        + refine (conv_spine_all_impl IHsp _). intros ? ? ? ? r H. exact H.
        + eapply cumul_Ind; eassumption.
      - now apply type_Sort.
      - now apply cumul_Sort. }

  (* --- cd_Construct.  Same chain, and the rule's own re-indexing premise
         takes it from the spine's end type to the conclusion, exactly the way
         [cd_CoFix]'s does. --------------------------------------------------- *)
  1:{ intros Γ' pb' i k u0 u' A0 T s args args' mdecl idecl cdecl wfΓ hd hc hc' hu
        sp IHsp hA hre IHre ht ht'.
      eapply cumul_Cumul with (A := T) (s := s).
      - eapply cumul_spine_App.
        + refine (conv_spine_all_impl IHsp _). intros ? ? ? ? r H. exact H.
        + eapply cumul_Construct; eassumption.
      - exact hA.
      - exact IHre. }

  (* --- cd_CoFix.  This is what the rule's last two premises are for:
         [cumul_CoFix] concludes at [dtype decl] and the re-indexing premise,
         at the checking layer, is exactly the third argument of
         [cumul_Cumul].  No appeal to uniqueness of types. ------------------ *)
  1:{ intros Γ' pb' mfix mfix' idx decl A0 s0 hnth wfΓ g g' t1 b1 t2 b2
        wf1 wf2 cm IHcm hAs hre IHre.
      eapply cumul_Cumul with (A := decl.(dtype)) (s := s0).
      - eapply cumul_CoFix; try eassumption.
        eapply All2_all_impl; [exact IHcm|].
        intros d d' r X. destruct X as [s _ H0 X0].
        destruct X0 as [hty IHty rest IHrest].
        destruct IHrest as [hbod IHbod hr _].
        exact (existT _ s (IHty, (IHbod, hr))).
      - exact hAs.
      - exact IHre. }

  (* --- cn_Rel --------------------------------------------------------- *)
  1:{ intros Γ' pb' n A hn. now apply cumul_Refl. }

  (* --- cn_Const ------------------------------------------------------- *)
  1:{ intros Γ' pb' c decl u0 u' wfΓ hd hc hc' hu. now eapply cumul_Const. }

  (* --- cn_App --------------------------------------------------------- *)
  1:{ intros Γ' pb' t0 t' a a' na A0 B s hprod ht IHt ha IHa hne hne'.
      eapply cumul_App; [eassumption|now apply spec_conv_pb|eassumption]. }

  (* --- cn_Case -------------------------------------------------------- *)
  1:{ intros Γ' pb' ci p p' ps c c' brs brs' typs indices indices' mdecl idecl
        predctx ptm predctx' ptm' hd hrelci hret hside hbrty hret' hside' hbrty'
        cp IHcp hc IHc hc2 IHc2 cb IHcb.
      (* the scrutinee mirror premise is dropped, as the other three mirrors
         already are: [cumul_Case] does not carry them *)
      eapply cumul_Case; try eassumption.
      1:{ destruct IHcp as [par IHpar rest IHrest].
          destruct IHrest as [hu _ rest2 IHrest2].
          destruct IHrest2 as [hctx _ hret2 IHret].
          repeat split.
          1: (eapply cumul_ctx_inst_all_impl; [exact IHpar|];
              intros x y z r H; exact H).
          1: exact hu.
          1: exact hctx.
          1: exact IHret. }
      1:{ eapply All3_all_impl; [exact IHcb|].
          intros br br' ty r X. destruct X as [h1 _ h2 IH2]. exact (h1, IH2). } }

  (* --- cn_Proj -------------------------------------------------------- *)
  1:{ intros Γ' pb' p c c' u0 mdecl idecl cdecl pdecl args sp hd hlen hsp
        hc IHc.
      (* one to one: [cn_Proj] and [cumul_Proj] carry the same premises *)
      now eapply cumul_Proj. }

  (* --- cn_Fix --------------------------------------------------------- *)
  1:{ intros Γ' pb' mfix mfix' idx decl hnth wfΓ g g' t1 b1 t2 b2 wf1 wf2 cm IHcm.
      eapply cumul_Fix; try eassumption.
      eapply All2_all_impl; [exact IHcm|].
      intros d d' r X. destruct X as [s _ H0 X0].
      destruct X0 as [hty IHty rest IHrest].
      destruct IHrest as [hbod IHbod hr _].
      exact (existT _ s (IHty, (IHbod, hr))). }

  (* --- cn_CoFix ------------------------------------------------------- *)
  1:{ intros Γ' pb' mfix mfix' idx decl hnth wfΓ g g' t1 b1 t2 b2 wf1 wf2 cm IHcm.
      eapply cumul_CoFix; try eassumption.
      eapply All2_all_impl; [exact IHcm|].
      intros d d' r X. destruct X as [s _ H0 X0].
      destruct X0 as [hty IHty rest IHrest].
      destruct IHrest as [hbod IHbod hr _].
      exact (existT _ s (IHty, (IHbod, hr))). }
Qed.

(** (O3) at the checking layer.  The [is_closed_context Γ] hypothesis is kept
    so that the statement matches [AlgoImpliesSpecStatement]; it is not used,
    see the head of this file. *)
Lemma algo_impl_spec (hO14 : @ConvTypeIndependenceStatement cf) Γ pb t u A :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> is_closed_context Γ -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.
Proof. intros d _. exact ((algo_impl_spec_all hO14 Γ pb).1 t u A d). Qed.

(** (O3) at the neutral layer, where the type is inferred. *)
Lemma neutral_impl_spec (hO14 : @ConvTypeIndependenceStatement cf) Γ pb t u A :
  Σ ;;; Γ ⊢ t ~N[pb] u ▹ A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.
Proof. exact ((algo_impl_spec_all hO14 Γ pb).2.2.1 t u A). Qed.

End Easy.

(* Expose the proved results at the named interfaces from [PCUICConvCheck],
   with dependencies quantified over environments where the interface
   requires it. *)
Lemma O2_whred1_cumulSpec {cf : checker_flags}
  (hbeta : forall Σ : global_env_ext, wf Σ -> beta_obligation Σ)
  (hirrel : forall Σ : global_env_ext, wf Σ -> iota_irrel_indices_independent Σ)
  (hDeep : forall Σ : global_env_ext, wf Σ -> DeepTypeComparisonSound Σ)
  (hcofix : forall Σ : global_env_ext, wf Σ -> CoFixCaseRhsStatement Σ) :
  @Whred1CumulSpecStatement cf.
Proof.
  intros Σ wfΣ Γ t u A ht r.
  now eapply (@whred1_cumulSpec cf Σ wfΣ (hbeta Σ wfΣ) (hirrel Σ wfΣ)
                (hDeep Σ wfΣ) (hcofix Σ wfΣ)).
Qed.

(** Checking soundness uses neutral type uniqueness to relate the inferred
   type of [cd_ne] to its expected type. *)
Lemma O3_algo_impl_spec {cf : checker_flags}
  (hbeta : forall Σ : global_env_ext, wf Σ -> beta_obligation Σ)
  (hirrel : forall Σ : global_env_ext, wf Σ -> iota_irrel_indices_independent Σ)
  (hDeep : forall Σ : global_env_ext, wf Σ -> DeepTypeComparisonSound Σ)
  (hcofix : forall Σ : global_env_ext, wf Σ -> CoFixCaseRhsStatement Σ)
  (hIndSpine : forall Σ : global_env_ext, wf Σ -> ind_spine_inversion Σ)
  (hRecordEta : forall Σ : global_env_ext, wf Σ -> record_eta_typing Σ)
  (hCtorSpine : forall Σ : global_env_ext, wf Σ -> record_eta_ctor_spine Σ) :
  @ConvTypeIndependenceStatement cf -> @AlgoImpliesSpecStatement cf.
Proof.
  intros hO14 Σ Γ pb t u A wfΣ wfΓ d.
  exact ((@algo_impl_spec_all cf Σ wfΣ (hbeta Σ wfΣ) (hirrel Σ wfΣ) (hDeep Σ wfΣ)
              (hcofix Σ wfΣ) (hIndSpine Σ wfΣ) (hRecordEta Σ wfΣ) (hCtorSpine Σ wfΣ)
              hO14 Γ pb).1 t u A d).
Qed.

(** Neutral soundness, projected from the mutual induction. *)
Lemma O3_neutral_impl_spec {cf : checker_flags}
  (hbeta : forall Σ : global_env_ext, wf Σ -> beta_obligation Σ)
  (hirrel : forall Σ : global_env_ext, wf Σ -> iota_irrel_indices_independent Σ)
  (hDeep : forall Σ : global_env_ext, wf Σ -> DeepTypeComparisonSound Σ)
  (hcofix : forall Σ : global_env_ext, wf Σ -> CoFixCaseRhsStatement Σ)
  (hIndSpine : forall Σ : global_env_ext, wf Σ -> ind_spine_inversion Σ)
  (hRecordEta : forall Σ : global_env_ext, wf Σ -> record_eta_typing Σ)
  (hCtorSpine : forall Σ : global_env_ext, wf Σ -> record_eta_ctor_spine Σ) :
  @ConvTypeIndependenceStatement cf -> @NeutralImpliesSpecStatement cf.
Proof.
  intros hO14 Σ Γ t u A wfΣ wfΓ d.
  exact ((@algo_impl_spec_all cf Σ wfΣ (hbeta Σ wfΣ) (hirrel Σ wfΣ) (hDeep Σ wfΣ)
              (hcofix Σ wfΣ) (hIndSpine Σ wfΣ) (hRecordEta Σ wfΣ) (hCtorSpine Σ wfΣ)
              hO14 Γ Conv).2.2.1 t u A d).
Qed.

(** (O10), verbatim.  Proved from [record_eta_spine] and [record_eta_ctor_spine],
    hence from the obligations those are parked on; the [wf_local] hypothesis
    of the statement is not needed. *)
Lemma O10_eta_record_pairwise {cf : checker_flags}
  (hIndSpine : forall Σ : global_env_ext, wf Σ -> ind_spine_inversion Σ)
  (hRecordEta : forall Σ : global_env_ext, wf Σ -> record_eta_typing Σ)
  (hCtorSpine : forall Σ : global_env_ext, wf Σ -> record_eta_ctor_spine Σ) :
  @EtaRecordPairwiseStatement cf.
Proof.
  intros Σ Γ pb t u p mdecl idecl cdecl pdecl univ args wfΣ wfΓ hd ind nargs
    hlen ht hu h.
  now eapply (@cumul_eta_record_pairwise cf Σ wfΣ (hIndSpine Σ wfΣ) (hRecordEta Σ wfΣ)
                (hCtorSpine Σ wfΣ)).
Qed.
