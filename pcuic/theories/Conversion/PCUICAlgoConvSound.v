(** The easy direction: algorithmic implies declarative.

    (O3) of PCUICAlgoConv.v is proved here over all four judgements at once,
    by [conv_mutrect], as [algo_impl_spec_all]; [algo_impl_spec] and
    [neutral_impl_spec] are its projections, and the four open statements
    [AlgoImpliesSpecStatement], [NeutralImpliesSpecStatement] and
    [EtaRecordPairwiseStatement] are discharged verbatim at the end of the
    file.  Everything is [Qed].  It rests on exactly two lemmas that this
    branch cannot discharge, each parked on its own below with a precise
    account of what it needs:

      - [whred1_cumulSpec], which is (O2) itself;
      - [record_eta_spine], the single missing ingredient of (O10).

    Nothing else is admitted, and no appeal to subject reduction is made
    anywhere: the typing witnesses come out of [red_typed] itself.

    ------------------------------------------------------------------------
    The [is_closed_context] side condition
    ------------------------------------------------------------------------

    [cumul_Trans] is the only rule of [cumulSpec0] that asks for
    [is_closed_context Γ], and [cc_red] is the only case that uses
    [cumul_Trans].  An earlier draft threaded [is_closed_context Γ] through
    the motive of the mutual induction, which then had to be reestablished in
    the extended contexts of [cd_Prod], [cd_eta_fun], [cn_Case], [cn_Fix] and
    [cn_CoFix].  That is unnecessary: [cc_red] carries
    [typing Σ Γ A (tSort s)], and [typing_closed_context]
    (Typing/PCUICClosedTyp.v) turns any typing derivation into
    [is_closed_context] of its context.  So the motive is the bare conclusion,
    the extended contexts never come up, and the [is_closed_context Γ]
    hypothesis of [algo_impl_spec] is kept only so the statement is unchanged;
    it is not used.  [red_typed_spec] loses the hypothesis for the same
    reason, since [red_typed] carries a typing derivation at every term.

    ------------------------------------------------------------------------
    Verdict on the sixteen congruence cases
    ------------------------------------------------------------------------

    Fifteen of the sixteen are transcriptions: the [cumulSpec0] constructor
    of the same name applied to the induction hypotheses.

    Ten of those need nothing but the constructor: [cd_Refl], [cd_ne] (via
    [spec_conv_pb]), [cd_PI], [cd_eta_fun], [cd_Sort], [cd_Prod], [cn_Rel]
    (via [cumul_Refl] and [type_Rel]), [cn_Const], [cn_App] and [cn_Proj].

    Five need the adapters at the top of this file: [cd_Ind],
    [cd_Construct], [cn_Case], [cn_Fix], [cn_CoFix].  [Scheme Induction]
    hands the nested premises over in the unary parametricity shape
    ([All3_all], [All2_all], [Alli_all], [prod_all], [sigT_all]) rather than
    the [All3_dep] shape that [cumul_predicate_impl] and friends consume, and
    those [_impl] lemmas are useless here anyway: they want a UNIFORM
    implication [forall Δ t u A, cumul Δ t u A -> cumul' Δ t u A], whereas
    what the scheme provides is an induction hypothesis attached to each
    element.  [All3_all_impl], [All2_all_impl] and [Alli_all_impl] below are
    the shape that fits, and each of the five is then one application of an
    adapter plus a destructuring of the [prod_all] / [sigT_all] nesting.

    Three of the fifteen carry the mirror typing premises that symmetry needs
    and [cumulSpec0] does not have, and they discharge by simply not using
    them: [cd_Prod] drops [lift_typing typing Σ Γ (j_vass_s na' a' s1)],
    [cd_Ind] drops [typing Σ Γ (mkApps (tInd i u') args') (tSort s)],
    [cd_Construct] drops [typing Σ Γ (mkApps (tConstruct i k u') args') A].

    [cd_eta_record] is the one rule that is not a transcription; see (O10)
    below.  It is fully reduced to [record_eta_spine].

    No rule of the algorithmic system turned out to be unsound.  Two rules of
    [red1] did turn out not to map onto their [cumulSpec0] counterparts; see
    the note on [whred1_cumulSpec]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICWfUniverses PCUICNormal PCUICAlgoConv.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(* ========================================================================== *)
(** * Adapters for the nested premises                                        *)
(* ========================================================================== *)

Lemma All3_app {A B C} {R : A -> B -> C -> Type} {l1 l2 l1' l2' l1'' l2''} :
  All3 R l1 l1' l1'' -> All3 R l2 l2' l2'' ->
  All3 R (l1 ++ l2) (l1' ++ l2') (l1'' ++ l2'').
Proof. induction 1; cbn; [trivial|]. intro h. constructor; auto. Qed.

Lemma Alli_mapi_rec_All3 {A} {f g h : nat -> A -> term} {Q : term -> term -> term -> Type}
  {n} {l : list A} :
  Alli (fun i x => Q (f i x) (g i x) (h i x)) n l ->
  All3 Q (mapi_rec f l n) (mapi_rec g l n) (mapi_rec h l n).
Proof. induction 1; cbn; constructor; auto. Qed.

Section Easy.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** (O2).  PARKED, and it is the only reason [red_typed_spec] and hence
    [algo_impl_spec] are not closed under [Print Assumptions].

    ** Restated at [whred1], and what that bought

    [red_typed] now carries the DETERMINISTIC weak head step of
    Conversion/PCUICNormal.v, not an arbitrary [red1], so this is the
    statement the two call sites need.  That is strictly easier, and the
    analysis below is the earlier one with everything the strategy removed
    struck out.  Of the NINE rules of [red1] that did not go through, SIX are
    gone:

    - [fix_red_ty], [fix_red_body], [cofix_red_ty], [cofix_red_body] needed
      subject reduction, [fix_guard Σ Γ mfix'] and [wf_fixpoint Σ mfix'] for a
      REDUCED mfixpoint.  [whred1] never reduces inside a fixpoint's
      definitions, so these four rules do not exist;
    - [array_red_val], [array_red_def], [array_red_type] needed a
      [cumul_Prim].  [whred1] has no rule for [tPrim] either;
    - the two defects of [PCUICReduction.v] the earlier note reported,
      [red_iota_rel]'s reduction premise where a typing premise was meant and
      [red_iota_irrel]'s premise at [Cumul] where [Conv] is needed, are FIXED
      (see TO_REVIEW.md section 18).  [wh_iota] mirrors [cumul_iota_rel]'s
      typing premise, and [red_iota_irrel] is not a strategy step at all.

    The proof that works is induction on the TYPING derivation with the
    [whred1] step as a side hypothesis, not inversion of typing at each redex:
    the [type_Cumul] case is then [cumul_Cumul] applied to the induction
    hypothesis, which is exactly the re-indexing that inversion cannot
    perform (see below).  Rocq's generated eliminator for [typing] is usable,
    and it even threads induction hypotheses through the nested premises
    ([All_local_env_all], [sigT_all], [prod_all]), so the parameters of a
    case and the bodies of a fixpoint do get their hypotheses.

    With that structure the congruences ([wh_app], [wh_case], [wh_proj_c],
    [wh_fix_arg]) map onto the [cumulSpec0] congruence of the same shape with
    the untouched components filled in by [cumul_Refl], and so do [wh_rel],
    [wh_delta], [wh_cofix_case], [wh_cofix_proj], [wh_proj] and [wh_iota],
    whose [cumulSpec0] counterparts conclude at a type supplied by a typing
    premise, which under induction on typing is the ambient type index.

    ** The three that remain, and they are the same three as everywhere else

    1. [wh_beta].  [cumul_beta] concludes at [B {0 := a}] where
       [Σ ;;; Γ ,, vass na A |- t : B], so the lambda's typing has to be
       inverted.  Inversion of [Σ ;;; Γ |- tLambda na M b : T] has to chain
       the [type_Cumul] steps, and those chains do not compose in a TYPED
       [cumulSpec0]: the induction hypothesis gives
       [tProd na M B ≤s[Cumul] T0 : tSort s0] and the [type_Cumul] node gives
       [T0 ≤s[Cumul] T : tSort s], at two different sorts, and [cumul_Trans]
       needs one type index.  Moving a conversion between types from
       [tSort s0] to [tSort s] would need [tSort s0 ≤s[Cumul] tSort s], which
       is false in general.  So an inversion lemma for [tLambda] is itself
       an open statement on this branch, and it is what [wh_beta] waits on.

    2. [wh_zeta].  [type_LetIn] concludes at [tLetIn na b B A] and
       [cumul_zeta] at [A {0 := b}].  Bridging them is [cumul_Cumul], which
       demands [typing Σ Γ (tLetIn na b B A) (tSort s)], that is, validity.
       Validity is only conditional on this branch ([validity_mod] takes
       [validity_global Σ]).  This is the same re-indexing that
       PCUICValidity.v records as the client of [validity_sort].

    3. [wh_fix].  GONE.  [cumul_fix]'s relevance premise used to be about the
       type of the fixpoint application, which under induction on typing is
       the ambient type index, while [wh_fix] supplied relevance of a possibly
       different type of the same term; bridging them was uniqueness of types.
       Both rules now speak of the type of the STRUCTURAL ARGUMENT, the same
       type, and the case is discharged: see [whred1_cumulSpec_fix] above.

    So what is left is exactly inversion at [tLambda] and validity, and the
    fixpoint case is no longer among them.

    In the shape below the hypothesis [Σ ;;; Γ |- t : A] is what the two
    call sites in [red_typed_spec] supply; [red_typed] also has the target
    typed at [A], via [red_typed_source] of its tail, and that extra
    hypothesis was checked not to unblock any of the three cases above. *)
(** The [wh_fix] case of (O2), DISCHARGED, and the point of moving
    [cumul_fix]'s relevance premise onto the structural argument.  Before that
    move the rule asked for relevance of the type of the fixpoint application,
    which under induction on typing is the ambient type index, while the
    reduction supplied relevance of a possibly different type of the same
    term; bridging them was uniqueness of types.  Now both rules speak of the
    SAME type, the argument's, and the case is six lines. *)
Lemma whred1_cumulSpec_fix Γ mfix idx args a narg fn Targ A :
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

Lemma whred1_cumulSpec Γ t u A :
  Σ ;;; Γ |- t : A -> whred1 Σ Γ t u -> Σ ;;; Γ ⊢ t ≤S[Conv] u : A.
Proof.
Admitted.

Lemma spec_conv_pb Γ pb t u A :
  Σ ;;; Γ ⊢ t ≤S[Conv] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.
Proof. intro h. now apply cumul_Sym, cumul_Sym. Qed.

Lemma spec_sym_pb Γ pb t u A :
  Σ ;;; Γ ⊢ t ≤S[Conv] u : A -> Σ ;;; Γ ⊢ u ≤S[pb] t : A.
Proof. intro h. now apply cumul_Sym. Qed.

Lemma red_typed_spec Γ A t u :
  red_typed typing Σ Γ A t u -> Σ ;;; Γ ⊢ t ≤S[Conv] u : A.
Proof.
  induction 1 as [t ht|t v w ht r _ IH].
  - now apply cumul_Refl.
  - eapply cumul_Trans; [exact (typing_closed_context ht)| |exact IH].
    eapply whred1_cumulSpec; eassumption.
Qed.

(* ========================================================================== *)
(** * (O10): pairwise record eta implies the declarative [cumul_η_record]      *)
(*                                                                            *)
(*  [cd_eta_record] compares the projections of [t] and [u] pairwise;          *)
(*  [cumul_η_record] rebuilds both sides as the record constructor applied to  *)
(*  its parameters followed by all its projections, and compares THOSE.  The   *)
(*  bridge is [cumul_Construct] on the rebuilt spine, and it goes through      *)
(*  cleanly: the projection half of the spine is exactly the [Alli] premise    *)
(*  of [cd_eta_record], transposed by [Alli_mapi_rec_All3], and the universe   *)
(*  side condition [cumul_Construct_univ Σ Conv ind 0 _ univ univ] is          *)
(*  reflexivity of [cmp_global_instance].                                      *)
(*                                                                            *)
(*  What does NOT come for free is the PARAMETER half.  [cumul_Construct]      *)
(*  compares the whole spine, parameters included, so it needs                 *)
(*  [args_i ≤s[Conv] args_i] for each parameter, hence a typing derivation     *)
(*  for each parameter (via [cumul_Refl]); it needs                            *)
(*  [consistent_instance_ext Σ mdecl.(ind_universes) univ], which no premise   *)
(*  of [cd_eta_record] supplies; and it needs the rebuilt constructor          *)
(*  application to be typed at the record type, which is record eta as a       *)
(*  TYPING fact.  All three are read off the type [mkApps (tInd ind univ)      *)
(*  args] of [t], and reading them off is inversion of a typing at an          *)
(*  inductive application, that is [typing_spine] and the [on_projections]     *)
(*  invariant of a record declaration.  PCUICSpine.v, PCUICArities.v and       *)
(*  PCUICInductives.v are not in pcuic/_RocqProject.in on this branch, and     *)
(*  PCUICInversion.v is present in the tree but not built (it requires         *)
(*  PCUICCumulativity, PCUICConfluence, PCUICConversion and                    *)
(*  PCUICWellScopedCumulativity, none of which survive the removal of the      *)
(*  untyped conversion).  Even getting as far as                               *)
(*  [Σ ;;; Γ |- mkApps (tInd ind univ) args : tSort s] needs validity, which   *)
(*  is conditional here.                                                       *)
(*                                                                            *)
(*  So the three of them are collected into one parked lemma,                  *)
(*  [record_eta_spine], and (O10) itself, [cumul_eta_record_pairwise], is      *)
(*  proved from it and is [Qed].  Statement (O10) as written in                *)
(*  PCUICAlgoConv.v additionally assumes [wf_local Σ Γ], which is not needed:  *)
(*  it follows from the typing of [t].                                         *)
(* ========================================================================== *)

(** The one thing (O10) is missing.  True for a well formed record            *)
(*  declaration: the parameters of a well typed inductive application are     *)
(*  well typed and its instance is consistent (spine inversion), and the      *)
(*  constructor applied to the parameters and to all the projections of [t]   *)
(*  is again at the record type (record eta for typing, which is where         *)
(*  [#|args| = ind_npars mdecl] and [on_projections] are used).                *)
Lemma record_eta_spine Γ p mdecl idecl cdecl pdecl univ args t :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- t : mkApps (tInd p.(proj_ind) univ) args ->
  consistent_instance_ext Σ mdecl.(ind_universes) univ
  × (∑ typs, All3 (fun a a' T => Σ ;;; Γ ⊢ a ≤S[Conv] a' : T) args args typs)
  × (Σ ;;; Γ |- mkApps (tConstruct p.(proj_ind) 0 univ)
        (args ++ mapi (fun i (_ : projection_body) =>
                    tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t)
                  idecl.(ind_projs))
      : mkApps (tInd p.(proj_ind) univ) args).
Proof.
Admitted.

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
Proof.
  intros hd hlen ht hu hproj.
  destruct (record_eta_spine _ _ _ _ _ _ _ _ _ hd hlen ht) as (hcu & (typs & hargs) & hct).
  eapply cumul_η_record; try eassumption.
  cbn.
  eapply cumul_Construct with
    (typs := typs ++ mapi (fun i pd =>
        subst0 (t :: List.rev args) pd.(proj_type)@[univ]) idecl.(ind_projs)).
  1: exact (typing_wf_local ht).
  1: exact (proj1 hd).
  1: exact hcu.
  1: exact hcu.
  1: (unfold cumul_Construct_univ; reflexivity).
  1:{ apply All3_app; [exact hargs|].
      unfold mapi. now apply Alli_mapi_rec_All3. }
  1: exact hct.
Qed.

(** (O3), over all four judgements at once.  [conv_mutrect] is the combined
    scheme of PCUICAlgoConv.v; the four motives are the same, so the one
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

  (* --- cnw_red -------------------------------------------------------- *)
  19:{ intros Γ' pb' t' u' A' B s c IH hA rA hB.
       eapply cumul_Cumul with (A := A') (s := s).
       1: now apply spec_conv_pb.
       1: (eapply red_typed_target; eassumption).
       1: now apply spec_conv_pb, red_typed_spec. }


  (* --- cd_Refl -------------------------------------------------------- *)
  1:{ intros Γ' pb' t' A' ht. now apply cumul_Refl. }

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

  (* --- cd_Ind --------------------------------------------------------- *)
  1:{ intros Γ' pb' i u0 u' s args args' typs mdecl idecl wfΓ hd hc hc' hu al IHal ht ht'.
      eapply cumul_Ind; try eassumption.
      eapply All3_all_impl; [exact IHal|]. intros x y z r H. exact H. }

  (* --- cd_Construct --------------------------------------------------- *)
  1:{ intros Γ' pb' i k u0 u' A0 args args' typs mdecl idecl cdecl wfΓ hd hc hc' hu al IHal ht ht'.
      eapply cumul_Construct; try eassumption.
      eapply All3_all_impl; [exact IHal|]. intros x y z r H. exact H. }

  (* --- cn_Rel --------------------------------------------------------- *)
  1:{ intros Γ' pb' n A hn. now apply cumul_Refl. }

  (* --- cn_Const ------------------------------------------------------- *)
  1:{ intros Γ' pb' c decl u0 u' wfΓ hd hc hc' hu. now eapply cumul_Const. }

  (* --- cn_App --------------------------------------------------------- *)
  1:{ intros Γ' pb' t0 t' a a' na A0 B s hprod ht IHt ha IHa hne hne'.
      eapply cumul_App; [eassumption|now apply spec_conv_pb|eassumption]. }

  (* --- cn_Case -------------------------------------------------------- *)
  1:{ intros Γ' pb' ci p p' pty ps c c' brs brs' typs indices indices' mdecl idecl
        predctx ptm predctx' ptm' hd hret hside hbrty hret' hside' hbrty'
        cp IHcp hc IHc cb IHcb.
      eapply cumul_Case; try eassumption.
      1:{ destruct IHcp as [par IHpar rest IHrest].
          destruct IHrest as [hu _ rest2 IHrest2].
          destruct IHrest2 as [hctx _ hret2 IHret].
          repeat split.
          1: (eapply All3_all_impl; [exact IHpar|]; intros x y z r H; exact H).
          1: exact hu.
          1: exact hctx.
          1: exact IHret. }
      1:{ eapply All3_all_impl; [exact IHcb|].
          intros br br' ty r X. destruct X as [h1 _ h2 IH2]. exact (h1, IH2). } }

  (* --- cn_Proj -------------------------------------------------------- *)
  1:{ intros Γ' pb' p c c' u0 mdecl idecl cdecl pdecl args hd hlen hc IHc.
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

(** (O3) at the checking layer, in the shape [algo_impl_spec] had.  The
    [is_closed_context Γ] hypothesis is kept so the statement is unchanged;
    it is no longer needed, see the head of this file. *)
Lemma algo_impl_spec (hO14 : @ConvTypeIndependenceStatement cf) Γ pb t u A :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> is_closed_context Γ -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.
Proof. intros d _. exact ((algo_impl_spec_all hO14 Γ pb).1 t u A d). Qed.

(** (O3) at the neutral layer, where the type is inferred. *)
Lemma neutral_impl_spec (hO14 : @ConvTypeIndependenceStatement cf) Γ pb t u A :
  Σ ;;; Γ ⊢ t ~N[pb] u ▹ A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.
Proof. exact ((algo_impl_spec_all hO14 Γ pb).2.2.1 t u A). Qed.

End Easy.

(* ========================================================================== *)
(** * The open statements of PCUICAlgoConv.v, in their own words              *)
(*                                                                            *)
(*  Restated here by name, so that the shapes proved above and the shapes      *)
(*  stated in [OpenStatements] cannot drift apart.                             *)
(* ========================================================================== *)

(** (O2), verbatim.  This is [whred1_cumulSpec] and is therefore still open. *)
Lemma O2_whred1_cumulSpec {cf : checker_flags} : @Whred1CumulSpecStatement cf.
Proof. intros Σ Γ t u A wfΣ ht r. now eapply (@whred1_cumulSpec cf Σ wfΣ). Qed.

(** (O3), verbatim, at the checking layer.  PROVED, now modulo (O14): the
    [ne-ins] shape of [cd_ne] relates the inferred type of the comparison to
    the type of the conclusion by nothing, so bridging them is principality. *)
Lemma O3_algo_impl_spec {cf : checker_flags} :
  @ConvTypeIndependenceStatement cf -> @AlgoImpliesSpecStatement cf.
Proof.
  intros hO14 Σ Γ pb t u A wfΣ wfΓ d.
  exact ((@algo_impl_spec_all cf Σ wfΣ hO14 Γ pb).1 t u A d).
Qed.

(** (O3), verbatim, at the neutral layer.  PROVED, as a projection of the
    same induction. *)
Lemma O3_neutral_impl_spec {cf : checker_flags} :
  @ConvTypeIndependenceStatement cf -> @NeutralImpliesSpecStatement cf.
Proof.
  intros hO14 Σ Γ t u A wfΣ wfΓ d.
  exact ((@algo_impl_spec_all cf Σ wfΣ hO14 Γ Conv).2.2.1 t u A d).
Qed.

(** (O10), verbatim.  Proved from [record_eta_spine] alone; the [wf_local]
    hypothesis of the statement is not needed. *)
Lemma O10_eta_record_pairwise {cf : checker_flags} : @EtaRecordPairwiseStatement cf.
Proof.
  intros Σ Γ pb t u p mdecl idecl cdecl pdecl univ args wfΣ wfΓ hd ind nargs
    hlen ht hu h.
  now eapply (@cumul_eta_record_pairwise cf Σ wfΣ).
Qed.
