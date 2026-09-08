(** The easy direction: algorithmic implies declarative.

    (O3) of PCUICAlgoConv.v is proved here over all four judgements at once,
    by [conv_mutrect], as [algo_impl_spec_all]; [algo_impl_spec] and
    [neutral_impl_spec] are its projections, and the four open statements
    [AlgoImpliesSpecStatement], [NeutralImpliesSpecStatement] and
    [EtaRecordPairwiseStatement] are discharged verbatim at the end of the
    file.  Everything is [Qed].  It rests on exactly two lemmas that this
    branch cannot discharge, each parked on its own below with a precise
    account of what it needs:

      - [red1_cumulSpec], which is (O2) itself;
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
    the note on [red1_cumulSpec]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICWfUniverses PCUICAlgoConv.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(* ========================================================================== *)
(** * Adapters for the nested premises                                        *)
(* ========================================================================== *)

Lemma All3_all_impl {A B C} {R : A -> B -> C -> Type}
  {PR : forall a b c, R a b c -> Type} {Q : A -> B -> C -> Type}
  {l l' l''} {a : All3 R l l' l''} :
  All3_all A B C R PR l l' l'' a ->
  (forall x y z r, PR x y z r -> Q x y z) ->
  All3 Q l l' l''.
Proof. intros h H. induction h; constructor; eauto. Qed.

Lemma All2_all_impl {A B} {R : A -> B -> Type}
  {PR : forall a b, R a b -> Type} {Q : A -> B -> Type}
  {l l'} {a : All2 R l l'} :
  All2_all A B R PR l l' a ->
  (forall x y r, PR x y r -> Q x y) ->
  All2 Q l l'.
Proof. intros h H. induction h; constructor; eauto. Qed.

Lemma Alli_all_impl {A} {P : nat -> A -> Type}
  {PP : forall n a, P n a -> Type} {Q : nat -> A -> Type}
  {n l} {a : Alli P n l} :
  Alli_all A P PP n l a ->
  (forall i x r, PP i x r -> Q i x) ->
  Alli Q n l.
Proof. intros h H. induction h; constructor; eauto. Qed.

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

    The proof that works is induction on the TYPING derivation with the
    [red1] step as a side hypothesis, not inversion of typing at each redex:
    the [type_Cumul] case is then [cumul_Cumul] applied to the induction
    hypothesis, which is exactly the re-indexing that inversion cannot
    perform (see below).  Rocq's generated eliminator for [typing] is usable,
    and it even threads induction hypotheses through the nested premises
    ([All_local_env_all], [sigT_all], [prod_all]), so the parameters of a
    case and the bodies of a fixpoint do get their hypotheses.

    With that structure, most cases are direct.  [type_Rel] against
    [red_rel] is a two line proof and was checked to go through; so do the
    congruence rules ([abs_red_l], [abs_red_r], [letin_red_def],
    [letin_red_ty], [letin_red_body], [app_red_l], [app_red_r],
    [prod_red_l], [prod_red_r], [proj_red], [case_red_param],
    [case_red_return], [case_red_discr], [case_red_brs]), each mapping onto
    the [cumulSpec0] congruence of the same shape with the untouched
    components filled in by [cumul_Refl]; and so do [red_delta],
    [red_cofix_case], [red_cofix_proj] and [red_proj], whose [cumulSpec0]
    counterparts conclude at a type supplied by a typing premise, which under
    induction on typing is the ambient type index.  [evar_red] is vacuous,
    since [typing] has no rule for [tEvar].

    Nine rules do not go through, for five distinct reasons.

    1. [red_beta].  [cumul_beta] concludes at [B {0 := a}] where
       [Σ ;;; Γ ,, vass na A |- t : B], so the lambda's typing has to be
       inverted.  Inversion of [Σ ;;; Γ |- tLambda na M b : T] has to chain
       the [type_Cumul] steps, and those chains do not compose in a TYPED
       [cumulSpec0]: the induction hypothesis gives
       [tProd na M B ≤s[Cumul] T0 : tSort s0] and the [type_Cumul] node gives
       [T0 ≤s[Cumul] T : tSort s], at two different sorts, and [cumul_Trans]
       needs one type index.  Moving a conversion between types from
       [tSort s0] to [tSort s] would need [tSort s0 ≤s[Cumul] tSort s], which
       is false in general.  So an inversion lemma for [tLambda] is itself
       an open statement on this branch, and it is what [red_beta] waits on.

    2. [red_zeta].  [type_LetIn] concludes at [tLetIn na b B A] and
       [cumul_zeta] at [A {0 := b}].  Bridging them is [cumul_Cumul], which
       demands [typing Σ Γ (tLetIn na b B A) (tSort s)], that is, validity.
       Validity is only conditional on this branch ([validity_mod] takes
       [validity_global Σ]).  This is the same re-indexing that
       PCUICValidity.v records as the client of [validity_sort].

    3. [red_fix].  [cumul_fix] needs [is_relevant typing Σ Γ T] for the T it
       concludes at, which under induction on typing is the ambient type
       index; [red_fix] supplies relevance of ITS OWN [T], a possibly
       different type of the same term.  Transporting relevance between two
       types of one term is uniqueness of types plus
       Conversion/PCUICSortRelevance.v's [compare_sort_relevance], and
       uniqueness of types is not available here.

    4. [fix_red_ty], [fix_red_body], [cofix_red_ty], [cofix_red_body].
       [cumul_Fix] and [cumul_CoFix] ask for [fix_guard Σ Γ mfix'],
       [wf_fixpoint Σ mfix'] and full typing of the REDUCED mfixpoint.  None
       of the three survives a reduction inside a type or a body without
       subject reduction, and the guard is an axiom.  [cumul_Fix]'s own
       comment in PCUICCumulativitySpec.v says exactly this.

    5. [array_red_val], [array_red_def], [array_red_type].  [cumulSpec0] has
       NO rule for [tPrim]: [cumul_Prim] is commented out
       (PCUICCumulativitySpec.v, just before the reduction rules), while
       [typing] does have [type_Prim].  So reduction inside a primitive array
       has no declarative counterpart at all, and these three cases are not
       merely hard, they are underivable as the two relations stand.  This is
       a gap in [cumulSpec0], not in the proof.

    Two further rules of [red1] look like defects rather than difficulties,
    and both are one line fixes in PCUICReduction.v, which is why they are
    reported rather than worked around here.

    6. [red_iota_rel] reads

         Σ ;;; Γ |- mkApps (tConstruct ci.(ci_ind) c u) args ⇝ T ->
         is_relevant typing Σ Γ T -> ...

       The first premise uses the REDUCTION notation, so it is a recursive
       [red1] premise, where the corresponding premise of [cumul_iota_rel]
       (and of [red_fix] two rules below, and of [red_iota_irrel] just above)
       is a TYPING premise, [... : T].  As written the rule demands that the
       scrutinee reduce, so iota never fires on a scrutinee already in normal
       form, and the [T] it binds is a reduct rather than a type, so
       [is_relevant typing Σ Γ T] says nothing about the relevance of the
       scrutinee's type, which is what [cumul_iota_rel] wants.  There is no
       way to map this rule onto [cumul_iota_rel].  Not a soundness problem
       (it only shrinks [red1]), but the mapping is impossible until the
       [⇝] is a [:].

    7. [red_iota_irrel] carries its branch premise at [<=s], that is at
       [Cumul], while [cumul_iota_irrel] carries it at the [pb] of its own
       conclusion.  [red1_cumulSpec] concludes at [Conv] (which is what
       [red_typed_spec] and then [cc_red] need, since [cc_red] uses the
       reduction sequences in both directions), so the premise is needed at
       [Conv] and only [Cumul] is available.

    In the shape below the hypothesis [Σ ;;; Γ |- t : A] is what the two
    call sites in [red_typed_spec] supply; [red_typed] also has the target
    typed at [A], via [red_typed_source] of its tail, and that extra
    hypothesis was checked not to unblock any of the seven cases above. *)
Lemma red1_cumulSpec Γ t u A :
  Σ ;;; Γ |- t : A -> red1 Σ Γ t u -> Σ ;;; Γ ⊢ t ≤S[Conv] u : A.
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
    eapply red1_cumulSpec; eassumption.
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
Lemma algo_impl_spec_all Γ pb :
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
  17:{ intros Γ' pb' t' u' A' B s c IH hA rA hB.
       eapply cumul_Cumul with (A := A') (s := s).
       1: now apply spec_conv_pb.
       1: (eapply red_typed_target; eassumption).
       1: now apply spec_conv_pb, red_typed_spec. }


  (* --- cd_Refl -------------------------------------------------------- *)
  1:{ intros Γ' pb' t' A' ht. now apply cumul_Refl. }

  (* --- cd_ne ---------------------------------------------------------- *)
  1:{ intros Γ' pb' t' u' A' c IH. now apply spec_conv_pb. }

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
  1:{ intros Γ' pb' na na' a a' b b' s1 s2 hna hj hj' ca IHa cb IHb.
      now eapply cumul_Prod. }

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
  1:{ intros Γ' pb' t0 t' a a' na A0 B s hprod ht IHt ha IHa.
      eapply cumul_App; [eassumption|now apply spec_conv_pb|eassumption]. }

  (* --- cn_Case -------------------------------------------------------- *)
  1:{ intros Γ' pb' ci p p' pty ps c c' brs brs' typs indices mdecl idecl
        predctx ptm hd hret hside hbrty cp IHcp hc IHc cb IHcb.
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
Lemma algo_impl_spec Γ pb t u A :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> is_closed_context Γ -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.
Proof. intros d _. exact ((algo_impl_spec_all Γ pb).1 t u A d). Qed.

(** (O3) at the neutral layer, where the type is inferred. *)
Lemma neutral_impl_spec Γ pb t u A :
  Σ ;;; Γ ⊢ t ~N[pb] u ▹ A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.
Proof. exact ((algo_impl_spec_all Γ pb).2.2.1 t u A). Qed.

End Easy.

(* ========================================================================== *)
(** * The open statements of PCUICAlgoConv.v, in their own words              *)
(*                                                                            *)
(*  Restated here by name, so that the shapes proved above and the shapes      *)
(*  stated in [OpenStatements] cannot drift apart.                             *)
(* ========================================================================== *)

(** (O2), verbatim.  This is [red1_cumulSpec] and is therefore still open. *)
Lemma O2_red1_cumulSpec {cf : checker_flags} : @Red1CumulSpecStatement cf.
Proof. intros Σ Γ t u A wfΣ ht r. now eapply (@red1_cumulSpec cf Σ wfΣ). Qed.

(** (O3), verbatim, at the checking layer.  PROVED. *)
Lemma O3_algo_impl_spec {cf : checker_flags} : @AlgoImpliesSpecStatement cf.
Proof.
  intros Σ Γ pb t u A wfΣ wfΓ d.
  exact ((@algo_impl_spec_all cf Σ wfΣ Γ pb).1 t u A d).
Qed.

(** (O3), verbatim, at the neutral layer.  PROVED, as a projection of the
    same induction. *)
Lemma O3_neutral_impl_spec {cf : checker_flags} : @NeutralImpliesSpecStatement cf.
Proof.
  intros Σ Γ t u A wfΣ wfΓ d.
  exact ((@algo_impl_spec_all cf Σ wfΣ Γ Conv).2.2.1 t u A d).
Qed.

(** (O10), verbatim.  Proved from [record_eta_spine] alone; the [wf_local]
    hypothesis of the statement is not needed. *)
Lemma O10_eta_record_pairwise {cf : checker_flags} : @EtaRecordPairwiseStatement cf.
Proof.
  intros Σ Γ pb t u p mdecl idecl cdecl pdecl univ args wfΣ wfΓ hd ind nargs
    hlen ht hu h.
  now eapply (@cumul_eta_record_pairwise cf Σ wfΣ).
Qed.
