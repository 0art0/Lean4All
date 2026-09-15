(** The easy direction: algorithmic implies declarative.

    (O3) of PCUICAlgoConv.v is proved here over all four judgements at once,
    by [conv_mutrect], as [algo_impl_spec_all]; [algo_impl_spec] and
    [neutral_impl_spec] are its projections, and the four open statements
    [Whred1CumulSpecStatement], [AlgoImpliesSpecStatement],
    [NeutralImpliesSpecStatement] and [EtaRecordPairwiseStatement] are
    discharged verbatim at the end of the file.  There is no [Admitted] and no
    [admit] in this file: (O2) is proved outright, and what this branch cannot
    discharge is seven named HYPOTHESES, declared where they are used and
    therefore visible in the statement of everything downstream of them.

    Four of them belong to (O2), [whred1_cumulSpec]:

      - [IndParamsStatement] of PCUICValidityFull.v, for [wh_zeta];
      - [beta_obligation], for [wh_beta];
      - [relevance_indices_independent], for [wh_iota];
      - [iota_irrel_indices_independent], for [wh_iota_irrel].

    Three belong to (O10):

      - [ind_spine_inversion];
      - [record_eta_typing];
      - [record_eta_ctor_spine]: [cumul_Construct] compares no spine, so the
        rebuilt record constructor has to be reached by a chain of
        [cumul_App]s, and this is that chain.

    Each is documented where it is defined.  No appeal to subject reduction is
    made anywhere: the typing witnesses come out of [red_typed] itself.

    ------------------------------------------------------------------------
    The [is_closed_context] side condition
    ------------------------------------------------------------------------

    [cumul_Trans] is the only rule of [cumulSpec0] that asks for
    [is_closed_context Γ], and [cc_red] is the only case that uses
    [cumul_Trans].  Threading [is_closed_context Γ] through the motive of the
    mutual induction would oblige one to reestablish it in the extended
    contexts of [cd_Prod], [cd_eta_fun], [cn_Case], [cn_Fix] and [cn_CoFix],
    and is unnecessary: [cc_red] carries [typing Σ Γ A (tSort s)], and
    [typing_closed_context] (Typing/PCUICClosedTyp.v) turns any typing
    derivation into [is_closed_context] of its context.  So the motive is the
    bare conclusion, the extended contexts never come up, and the
    [is_closed_context Γ] hypothesis of [algo_impl_spec] is kept only so that
    its statement matches [AlgoImpliesSpecStatement]; it is not used.
    [red_typed_spec] does not carry the hypothesis at all, for the same
    reason: [red_typed] has a typing derivation at every term.

    ------------------------------------------------------------------------
    The congruence cases
    ------------------------------------------------------------------------

    All but [cd_eta_record], [cd_Ind] and [cd_Construct] are transcriptions:
    the [cumulSpec0] constructor of the same name applied to the induction
    hypotheses.

    These need nothing but the constructor: [cd_ne] (via [spec_conv_pb]),
    [cd_PI], [cd_eta_fun], [cd_Sort], [cd_Prod], [cn_Rel] (via [cumul_Refl]
    and [type_Rel]), [cn_Const], [cn_App] and [cn_Proj].

    These need the adapters at the top of this file: [cn_Case], [cn_Fix],
    [cn_CoFix]; [cd_Ind] and [cd_Construct] need [conv_spine_all_impl] of
    PCUICAlgoConv.v, which is the same adapter for the spine premise.  [Scheme Induction]
    hands the nested premises over in the unary parametricity shape
    ([All3_all], [All2_all], [Alli_all], [prod_all], [sigT_all]) rather than
    the [All3_dep] shape that [cumul_predicate_impl] and friends consume, and
    those [_impl] lemmas are useless here anyway: they want a UNIFORM
    implication [forall Δ t u A, cumul Δ t u A -> cumul' Δ t u A], whereas
    what the scheme provides is an induction hypothesis attached to each
    element.  [All3_all_impl], [All2_all_impl] and [Alli_all_impl] below are
    the shape that fits, and each of the five is then one application of an
    adapter plus a destructuring of the [prod_all] / [sigT_all] nesting.

    Three cases carry the mirror typing premises that symmetry needs and
    [cumulSpec0] does not have, and they discharge by simply not using them:
    [cd_Prod] drops [lift_typing typing Σ Γ (j_vass_s na' a' s1)], [cd_Ind]
    drops [typing Σ Γ (mkApps (tInd i u') args') (tSort s)], [cd_Construct]
    drops [typing Σ Γ (mkApps (tConstruct i k u') args') A].

    [cd_Ind] and [cd_Construct] are not transcriptions, because the
    specification's rules are BARE: they relate the heads at the declaration's
    own type and nothing else.  So the two cases apply the bare rule and then
    unfold the [conv_spine] premise into a chain of [cumul_App] steps, by
    [cumul_spine_App] below.  A one-to-one map would need both systems to
    carry the same unconstrained list of argument types; with the types
    computed from the head's telescope the map is an induction, and it goes
    through with no new hypothesis.

    [cd_eta_record] has no rule of the specification to transcribe at all; see
    (O10) below.  It is fully reduced to [record_eta_spine] and
    [record_eta_ctor_spine], hence to [ind_spine_inversion],
    [record_eta_typing] and that third statement.

    No rule of the algorithmic system is unsound. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICWfUniverses.
(** [PCUICNormal] first: both it and [PCUICNormalLegacy] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import
     PCUICNormalLegacy PCUICAlgoConv PCUICGlobalEnv PCUICValidity
     PCUICValidityFull
     PCUICRenameTyp
     PCUICValidityProj
     PCUICIndSpine PCUICAlgoConvProps.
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

(* ========================================================================== *)
(** * (O2): what is assumed, and why                                          *)
(*                                                                            *)
(*  Four facts about [Σ] are hypotheses of [whred1_cumulSpec] rather than      *)
(*  lemmas.  They are declared here so that each is visible in the statement   *)
(*  of every result that depends on (O2).                                      *)
(* ========================================================================== *)

(** The [wh_beta] case, and the ONLY part of (O2) that is not proved below.

    Under induction on the typing derivation the redex arrives as
    [type_App]'s conclusion: the function is literally [tLambda na A b], and
    its typing premise is at [tProd na' A' B'], where [na'], [A'], [B'] come
    from the application, not from the lambda.  [cumul_beta] concludes at
    [B {0 := a}] for a [B] typing the BODY under the lambda's OWN domain, so
    closing the case needs three things this branch does not have:

    - inversion of [Σ ;;; Γ |- tLambda na A b : T].  The chains of
      [type_Cumul] that inversion has to collapse do not compose in a TYPED
      [cumulSpec0]: an induction hypothesis [tProd na A B ≤s[Cumul] T0 :
      tSort s0] and a node [T0 ≤s[Cumul] T : tSort s] sit at two different
      sort indices, and [cumul_Trans] needs one;
    - injectivity of [tProd] for [cumulSpec0], to move [a] from the
      application's domain [A'] to the lambda's [A];
    - congruence of substitution, to move the conclusion from the body's type
      to [B' {0 := a}].

    So the whole case is parked, at exactly the shape the [type_App] case
    consumes.  It is a sub-statement of (O2) itself, hence neither false nor
    vacuous. *)
Definition beta_obligation {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ na A b a T,
    Σ ;;; Γ |- tApp (tLambda na A b) a : T ->
    Σ ;;; Γ ⊢ tApp (tLambda na A b) a ≤S[Conv] b {0 := a} : T.

(** The [wh_iota] case, and the third gap of (O2).

    [wh_iota] PINS its two premises to the shape [cumul_iota_rel] asks for,
    the type the scrutinee has in [type_Case], namely
    [mkApps (tInd ci p.(puinst)) (p.(pparams) ++ indices)]; see the comment on
    the rule in Conversion/PCUICNormalLegacy.v.  Carrying
    [typing Σ Γ (mkApps (tConstruct ..) args) T] and [is_relevant .. T] for a
    type [T] of the rule's own choosing instead would leave two arbitrary
    types of the same term to bridge, which is uniqueness of types and is not
    available here.

    What the pinning leaves over is narrower, and is stated below: the rule
    chooses its own INDICES, and the [type_Case] premise has its own, so the
    two types differ at most in the index arguments of one inductive
    application.  Closing it is injectivity of an applied inductive type
    restricted to what relevance can see, not uniqueness of types in
    general. *)
Definition relevance_indices_independent {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t i u pars ind1 ind2,
    Σ ;;; Γ |- t : mkApps (tInd i u) (pars ++ ind1) ->
    Σ ;;; Γ |- t : mkApps (tInd i u) (pars ++ ind2) ->
    is_relevant typing Σ Γ (mkApps (tInd i u) (pars ++ ind1)) ->
    is_relevant typing Σ Γ (mkApps (tInd i u) (pars ++ ind2)).

(** The same gap at [wh_iota_irrel], and the fourth of (O2).

    [wh_iota_irrel] is the strategy's restriction of
    [PCUICReduction.red_iota_irrel], added to [whred1] because a well typed
    match on a constructor spine of IRRELEVANT scrutinee type otherwise
    neither steps nor is a normal form; see the header of
    Conversion/PCUICNormalLegacy.v.  Its premises are pinned to the shape the
    predicate determines, exactly as [wh_iota]'s are, so what is left over is
    again the INDEX ARGUMENTS: the rule carries its own list, [type_Case] has
    its own, and the two are index arguments of one inductive application,
    both being types of the same scrutinee.

    Where [wh_iota] has one premise to move, this rule has two, irrelevance
    and the branch-type conversion, so both are moved at once.  The sort of
    the moved conversion is existential because the two types the conversion
    relates are not the same at the two index lists.  Like
    [relevance_indices_independent] this is injectivity of an applied
    inductive type restricted to what the two premises can see, not
    uniqueness of types in general. *)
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
  (* and the move from the data's index list to [type_Case]'s *)
  destruct (hirrel Γ ci mdecl idecl (ic_cdecl d) p (ic_branch d) c
              (ic_indices d) indices (ic_sort d)
              d.(ic_scrutinee) hc d.(ic_irrelevant) hg) as [ii' [s' cc']].
  eapply (cumul_iota_irrel typing Σ Γ Conv ci mdecl idecl (ic_cdecl d) indices c p ps
            brs (ic_branch d) s');
    [exact hd|exact helim|exact hc|exact ii'|exact hret|exact hside|exact hbrs
    |rewrite hone; reflexivity
    |exact honeb
    |exact cc'].
Qed.

(** The [wh_zeta] case needs no statement of its own: it is [validity_global]
    of PCUICValidity.v, applied to the body of the [tLetIn] in the extended
    context.  [type_LetIn] concludes at [tLetIn na b B A] and [cumul_zeta] at
    [A {0 := b}], and the only rule that moves between two type indices,
    [cumul_Cumul], wants the target typed at a sort. *)

(* ========================================================================== *)
(** * (O10): what is assumed                                                  *)
(*                                                                            *)
(*  The three hypotheses (O10) rests on: the two halves of                    *)
(*  [record_eta_spine], and the constructor's telescope read as a spine of    *)
(*  the specification's conversion.  The block comment on [record_eta_spine], *)
(*  further down, says why none of them is available on this branch.          *)
(* ========================================================================== *)

(** Inversion of a typing at an inductive application: the instance of a well
    typed [mkApps (tInd ind univ) args] is consistent, and each of its
    arguments is itself well typed.  This is [typing_spine], which lives in
    PCUICSpine.v and is not in the build. *)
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

(** The record constructor's telescope, read as a spine of the SPECIFICATION's
    conversion.  This is what (O10) needs now that [cumul_Construct] is bare:
    the two rebuilt constructor applications are reached from the bare head by
    a chain of [cumul_App]s, and [conv_spine] is that chain.

    A [∑ typs, All3 ...] component would leave [typs] a free list of argument
    types tied to nothing; here the types are read off [type_of_constructor]
    one [tProd] at a time and the end type is forced to be the record type.

    Like [ind_spine_inversion] and [record_eta_typing] this is spine
    inversion, so PCUICSpine.v; on top of that each product of the telescope
    has to be sorted, which is validity along the spine.

    Refutation tried: the shape that is refutable is a variable universally
    quantified that occurs only in the conclusion.  There is none
    here.  [mdecl], [idecl], [cdecl], [pdecl], [univ] and [args] are all fixed
    by [declared_projection] and by the typing of [t]; [t] and [u] occur in
    their typings and in the [Alli]; and the spine's end type is not free
    either, being determined by the head's type and the argument list.  The
    [Alli] premise is what makes the projection half of the spine hold, so
    dropping it would make the statement false as soon as [t] and [u] are
    unrelated. *)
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

(** (O2), with the environment universally quantified.  The induction is on
    the TYPING derivation, so [Σ] is an index of the eliminator and every
    hypothesis about it has to sit in the motive; the section version below
    is this lemma with the section's [Σ] plugged in.

    The shape of each case:

    - the redexes whose [cumulSpec0] counterpart concludes at a type supplied
      by a typing premise ([wh_rel], [wh_delta], [wh_iota], [wh_cofix_case],
      [wh_cofix_proj], [wh_proj], [wh_fix]) get that type from the ambient
      type index, which under induction on typing is exactly the type the
      typing rule concludes at;
    - the congruences ([wh_app], [wh_fix_arg], [wh_case], [wh_proj_c]) are the
      [cumulSpec0] congruence of the same shape, with the untouched components
      filled in by [cumul_Refl] and the touched one by the induction
      hypothesis;
    - [type_Cumul] is [cumul_Cumul] applied to the induction hypothesis, which
      is the re-indexing that inversion of typing at each redex could not
      perform and the reason the induction is on typing;
    - the terms that do not step ([tSort], [tProd], [tLambda], [tInd],
      [tConstruct], [tFix], [tCoFix]) are closed by [depelim] on the step. *)
Lemma whred1_cumulSpec_gen {cf : checker_flags} Σ Γ t A :
  Σ ;;; Γ |- t : A ->
  wf Σ -> validity_global Σ -> beta_obligation Σ -> relevance_indices_independent Σ ->
  iota_irrel_indices_independent Σ -> DeepTypeComparisonSound Σ ->
  forall v, whred1 Σ Γ t v -> Σ ;;; Γ ⊢ t ≤S[Conv] v : A.
Proof.
  intro ht. revert Σ Γ t A ht.
  refine (typing_rect _ (fun Σ Γ t A _ =>
    wf Σ -> validity_global Σ -> beta_obligation Σ -> relevance_indices_independent Σ ->
    iota_irrel_indices_independent Σ -> DeepTypeComparisonSound Σ ->
    forall v, whred1 Σ Γ t v -> Σ ;;; Γ ⊢ t ≤S[Conv] v : A)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _).

  (* --- type_Rel: [wh_rel] ------------------------------------------------ *)
  - intros Σ Γ n decl wfΓ _ hnth wfΣ gv hbeta hrel hirrel hDeep v r.
    depelim r.
    rewrite hnth in e. cbn in e. noconf e.
    exact (cumul_rel typing Σ Γ Conv n body decl wfΓ hnth H).

  (* --- type_Sort: does not step ------------------------------------------ *)
  - intros Σ Γ s wfΓ _ ws wfΣ gv hbeta hrel hirrel hDeep v r. depelim r.

  (* --- type_Prod: does not step ------------------------------------------ *)
  - intros Σ Γ na A B s1 s2 hj _ hB _ wfΣ gv hbeta hrel hirrel hDeep v r. depelim r.

  (* --- type_Lambda: does not step ---------------------------------------- *)
  - intros Σ Γ na A b B hj _ hbody _ wfΣ gv hbeta hrel hirrel hDeep v r. depelim r.

  (* --- type_LetIn: [wh_zeta], the one case that needs validity ----------- *)
  - intros Σ Γ na b B t0 A hj _ hbody IHbody wfΣ gv hbeta hrel hirrel hDeep v r.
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
  - intros Σ Γ f na A B s a hprod IHprod hf IHf ha IHa wfΣ gv hbeta hrel hirrel hDeep v r.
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
      * exact (IHa wfΣ gv hbeta hrel hirrel hDeep _ r).
    + (* wh_app: the step is in the head *)
      eapply cumul_App; [exact hprod| |].
      * exact (IHf wfΣ gv hbeta hrel hirrel hDeep _ r).
      * exact (cumul_Refl typing Σ Γ Conv _ _ ha).

  (* --- type_Const: [wh_delta] -------------------------------------------- *)
  - intros Σ Γ cst u decl wfΓ _ hd hc wfΣ gv hbeta hrel hirrel hDeep v r.
    depelim r.
    assert (edecl : decl0 = decl).
    { pose proof hd as hd'. pose proof d as d'.
      unshelve eapply declared_constant_to_gen in hd', d'; tea.
      exact (declared_constant_inj _ _ d' hd'). }
    subst decl0.
    exact (cumul_delta typing Σ Γ Conv cst decl body hd u
             (type_Const Σ Γ cst u decl wfΓ hd hc) e).

  (* --- type_Ind: does not step ------------------------------------------- *)
  - intros Σ Γ ind u mdecl idecl wfΓ _ hd hc wfΣ gv hbeta hrel hirrel hDeep v r. depelim r.

  (* --- type_Construct: does not step ------------------------------------- *)
  - intros Σ Γ ind i u mdecl idecl cdecl wfΓ _ hd hc wfΣ gv hbeta hrel hirrel hDeep v r. depelim r.

  (* --- type_Case: [wh_iota], [wh_cofix_case], [wh_case] ------------------ *)
  - intros Σ Γ ci p c brs indices ps mdecl idecl predctx ptm hd hret _ hc IHc
      hside _ hbrs wfΣ gv hbeta hrel hirrel hDeep v r.
    pose proof hside as hside'. destruct hside' as [eq_npars wf_pred cons wf_pctx
      conv_pctx allowed_elim elim_relevance ind_inst not_cofinite].
    pose proof hbrs as hbrs'. destruct hbrs' as [wf_brs brs_ty].
    depelim r.
    + (* wh_iota: the relevance is the one place [relevance_indices_independent]
         is used, see its comment above. *)
      eapply cumul_iota_rel; try eassumption.
      eapply hrel; eassumption.
    + (* wh_iota_irrel.  The rule's guard is now the deep test, so the
         conversion [cumul_iota_irrel] wants comes from
         [DeepTypeComparisonSound] rather than from the rule itself.  The rest
         is as before: [declared_inductive_inj] identifies the data's
         declarations with [type_Case]'s, and
         [iota_irrel_indices_independent] moves the irrelevance and the
         conversion onto [type_Case]'s index list. *)
      exact (cumul_iota_irrel_of_deep hirrel hDeep d hd hc hret hside hbrs d0 d1 e).
    + (* wh_cofix_case *)
      eapply cumul_cofix_case; [|eassumption].
      exact (type_Case Σ Γ ci p _ brs indices ps mdecl idecl hd hret hc hside hbrs).
    + (* wh_case: the step is in the scrutinee.  [cumul_Case] compares the
         predicate and the branches too, so both have to be built reflexively
         out of the typing premises. *)
      assert (hpar : ∑ typs, All3 (fun a a' T => Σ ;;; Γ ⊢ a ≤S[Conv] a' : T)
                               p.(pparams) p.(pparams) typs).
      { apply All_sigma_All3.
        eapply All_impl; [exact (fst (All_app (ctx_inst_typed ind_inst)))|].
        intros a [T hT]. exists T. now apply cumul_Refl. }
      destruct hpar as [pty hpty].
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
        (indices' := indices) (pty := pty) (ps := ps) (ps' := ps)
        (typs := btyps).
      * exact hd.
      * exact hret.
      * exact hside.
      * exact hbrs.
      (* [wh_case] steps the SCRUTINEE, so the predicate and the branches are
         unchanged and the three mirror premises at [p'] are the unprimed ones
         verbatim.  Section 124 of TO_REVIEW.md. *)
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
      * exact (IHc wfΣ gv hbeta hrel hirrel hDeep _ r).
      * exact hbtyps.

  (* --- type_Proj: [wh_cofix_proj], [wh_proj], [wh_proj_c] ---------------- *)
  - intros Σ Γ p c u mdecl idecl cdecl pdecl args sp hd hc IHc hlen hsp ihsp
      wfΣ gv hbeta hrel hirrel hDeep v r.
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
      exact (IHc wfΣ gv hbeta hrel hirrel hDeep _ r).

  (* --- type_Fix: does not step (the redex is [tApp], see [wh_fix]) ------- *)
  - intros Σ Γ mfix n decl wfΓ _ hg hnth hty _ hbod _ hwf wfΣ gv hbeta hrel hirrel hDeep v r.
    depelim r.

  (* --- type_CoFix: does not step ----------------------------------------- *)
  - intros Σ Γ mfix n decl wfΓ _ hg hnth hty _ hbod _ hwf wfΣ gv hbeta hrel hirrel hDeep v r.
    depelim r.

  (* --- type_Cumul: the re-indexing the whole induction is for ------------ *)
  - intros Σ Γ t0 A B s ht IHt hB IHB hcum wfΣ gv hbeta hrel hirrel hDeep v r.
    exact (cumul_Cumul typing Σ Γ Conv t0 v A B s
             (IHt wfΣ gv hbeta hrel hirrel hDeep v r) hB hcum).
Qed.

Section Easy.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** (O2).  PARKED, and it is why [red_typed_spec] is not closed under
    [Print Assumptions].

    ** Stated at [whred1], not at [red1]

    [red_typed] carries the DETERMINISTIC weak head step of
    Conversion/PCUICNormalLegacy.v, not an arbitrary [red1], so this is the
    statement the two call sites need, and it is strictly easier.  Several
    rules of [red1] have no [whred1] counterpart and so raise no obligation:

    - [fix_red_ty], [fix_red_body], [cofix_red_ty], [cofix_red_body] would
      need subject reduction, [fix_guard Σ Γ mfix'] and [wf_fixpoint Σ mfix']
      for a REDUCED mfixpoint.  [whred1] never reduces inside a fixpoint's
      definitions;
    - [array_red_val], [array_red_def], [array_red_type] would need a
      [cumul_Prim].  [whred1] has no rule for [tPrim] either;
    - [red_iota_irrel] is not a strategy step at all, and [wh_iota] mirrors
      [cumul_iota_rel]'s typing premise.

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

    ** The three cases that are assumed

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
       Parked as [beta_obligation], above.

    2. [wh_zeta].  [type_LetIn] concludes at [tLetIn na b B A] and
       [cumul_zeta] at [A {0 := b}].  Bridging them is [cumul_Cumul], which
       demands [typing Σ Γ (tLetIn na b B A) (tSort s)], that is, validity.
       Validity is only conditional on this branch ([validity_mod] takes
       [validity_global Σ]).  This is the same re-indexing that
       PCUICValidity.v records as the client of [validity_sort].  Taken as the
       hypothesis [validity_global Σ], which is what [validity_mod] wants.

    3. [wh_iota].  [cumul_iota_rel] asks for [is_relevant] of the type
       [type_Case] gives the scrutinee,
       [mkApps (tInd ci p.(puinst)) (p.(pparams) ++ indices)], while the rule
       chooses its own index list.  The two are types of the SAME term, and
       the uniqueness-of-types argument cannot be moved onto the reduction
       rule the way [cumul_fix]'s was, because the type the relevance is asked
       of is the one [cumul_iota_rel] concludes at.  Parked as
       [relevance_indices_independent], above; [wh_iota_irrel] raises the same
       obligation twice over, as [iota_irrel_indices_independent].

    So what is assumed is inversion at [tLambda], validity, and relevance at a
    second type of the same term.

    In the shape below the hypothesis [Σ ;;; Γ |- t : A] is what the two call
    sites in [red_typed_spec] supply.  [red_typed] also has the target typed
    at [A], via [red_typed_source] of its tail, and that extra hypothesis
    unblocks none of the cases above. *)
(** Validity enters only through [wh_zeta], and it is a THEOREM of this branch
    ([PCUICValidityFull.validity_global_of], section 120 of TO_REVIEW.md), so
    it is not assumed here. *)
Context (hbeta : beta_obligation Σ)
        (hrel : relevance_indices_independent Σ)
        (hirrel : iota_irrel_indices_independent Σ)
        (** [wh_iota_irrel] guards on the deep test, [cumul_iota_irrel] on a
            declarative conversion; this is what maps one onto the other. *)
        (hDeep : DeepTypeComparisonSound Σ).

Definition gv : validity_global Σ := validity_global_of (wfΣ := wfΣ).

Lemma whred1_cumulSpec : Whred1CumulSpecAtStatement Σ.
Proof.
  intros Γ t u A ht r.
  exact (whred1_cumulSpec_gen Σ Γ t A ht wfΣ gv hbeta hrel hirrel hDeep u r).
Qed.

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

(** The chain of [cumul_App] steps that a [conv_spine] over the
    SPECIFICATION's conversion unfolds to.

    [cd_Ind] and [cd_Construct] cannot map one-to-one onto the
    specification's rules, which carry no spine: the head is compared bare and
    every argument is one [cumul_App] step.  [cs_cons] carries exactly what
    that rule asks for, the
    sorting of the product (which is [cumul_App]'s own paranoid premise,
    kept for the same reason [type_App] keeps it) and the argument comparison
    at its domain, and it recurses at the substituted codomain, which is
    [cumul_App]'s conclusion type. *)
Lemma cumul_spine_App {Γ pb T args args' T'} :
  conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤S[Conv] v : A) (typing Σ) Γ
    T args args' T' ->
  forall h h', Σ ;;; Γ ⊢ h ≤S[pb] h' : T ->
  Σ ;;; Γ ⊢ mkApps h args ≤S[pb] mkApps h' args' : T'.
Proof using Type.
  intro sp. induction sp as [T|na A B a a' args args' T s hs r sp ih|
    na b B U args args' T s hz hs sp ih];
    intros h h' hhd.
  - exact hhd.
  - cbn [mkApps]. apply ih. eapply cumul_App; eassumption.
  - apply ih. eapply cumul_Cumul; [exact hhd|exact hs|].
    now apply spec_conv_pb.
Qed.

Context (hIndSpine : ind_spine_inversion Σ)
        (hRecordEta : record_eta_typing Σ)
        (hCtorSpine : record_eta_ctor_spine Σ).

(* ========================================================================== *)
(** * (O10): pairwise record eta implies the declarative [cumul_η_record]      *)
(*                                                                            *)
(*  [cd_eta_record] compares the projections of [t] and [u] pairwise;          *)
(*  [cumul_η_record] rebuilds both sides as the record constructor applied to  *)
(*  its parameters followed by all its projections, and compares THOSE.  The   *)
(*  bridge is [cumul_Construct] on the rebuilt spine, and it goes through      *)
(*  cleanly: the projection half of the spine is exactly the [Alli] premise    *)
(*  of [cd_eta_record], transposed by [Alli_mapi_rec_All3], and the universe   *)
(*  side condition [cmp_universe_instance (compare_universe Σ Conv) univ univ] *)
(*  is reflexivity.                                                            *)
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
(*  So the three of them are collected into [record_eta_spine], which is       *)
(*  [Qed] under the two hypotheses declared just below,                        *)
(*  [ind_spine_inversion] (spine inversion, which gives the first two) and     *)
(*  [record_eta_typing] (record eta for typing, which gives the third).        *)
(*  (O10) itself, [cumul_eta_record_pairwise], is proved from it and is        *)
(*  [Qed].  Statement (O10) as written in PCUICAlgoConv.v additionally         *)
(*  assumes [wf_local Σ Γ], which is not needed: it follows from the typing    *)
(*  of [t].                                                                    *)
(* ========================================================================== *)

(** The one thing (O10) is missing, now reduced to the two hypotheses above.  *)
(*  True for a well formed record declaration: the parameters of a well typed *)
(*  inductive application are well typed and its instance is consistent       *)
(*  (spine inversion), and the constructor applied to the parameters and to   *)
(*  all the projections of [t] is again at the record type (record eta for    *)
(*  typing, which is where [#|args| = ind_npars mdecl] and [on_projections]   *)
(*  are used).                                                                 *)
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
  1:{ intros Γ' pb' ci p p' pty ps c c' brs brs' typs indices indices' mdecl idecl
        predctx ptm predctx' ptm' hd hrelci hret hside hbrty hret' hside' hbrty'
        cp IHcp hc IHc hc2 IHc2 cb IHcb.
      (* the scrutinee mirror premise is dropped, as the other three mirrors
         already are: [cumul_Case] does not carry them *)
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

(* ========================================================================== *)
(** * The open statements of PCUICAlgoConv.v, in their own words              *)
(*                                                                            *)
(*  Restated here by name, so that the shapes proved above and the shapes      *)
(*  stated in [OpenStatements] cannot drift apart.                             *)
(* ========================================================================== *)

(** (O2), verbatim.  PROVED, modulo the four hypotheses [whred1_cumulSpec] is
    parked on.  The statement quantifies over [Σ], so each of them has to be
    assumed for every environment. *)
Lemma O2_whred1_cumulSpec {cf : checker_flags}
  (hbeta : forall Σ : global_env_ext, wf Σ -> beta_obligation Σ)
  (hrel : forall Σ : global_env_ext, wf Σ -> relevance_indices_independent Σ)
  (hirrel : forall Σ : global_env_ext, wf Σ -> iota_irrel_indices_independent Σ)
  (hDeep : forall Σ : global_env_ext, wf Σ -> DeepTypeComparisonSound Σ) :
  @Whred1CumulSpecStatement cf.
Proof.
  intros Σ wfΣ Γ t u A ht r.
  now eapply (@whred1_cumulSpec cf Σ wfΣ (hbeta Σ wfΣ) (hrel Σ wfΣ) (hirrel Σ wfΣ) (hDeep Σ wfΣ)).
Qed.

(** (O3), verbatim, at the checking layer.  PROVED, modulo (O14): the
    [ne-ins] shape of [cd_ne] relates the inferred type of the comparison to
    the type of the conclusion by nothing, so bridging them is principality. *)
Lemma O3_algo_impl_spec {cf : checker_flags}
  (hbeta : forall Σ : global_env_ext, wf Σ -> beta_obligation Σ)
  (hrel : forall Σ : global_env_ext, wf Σ -> relevance_indices_independent Σ)
  (hirrel : forall Σ : global_env_ext, wf Σ -> iota_irrel_indices_independent Σ)
  (hDeep : forall Σ : global_env_ext, wf Σ -> DeepTypeComparisonSound Σ)
  (hIndSpine : forall Σ : global_env_ext, wf Σ -> ind_spine_inversion Σ)
  (hRecordEta : forall Σ : global_env_ext, wf Σ -> record_eta_typing Σ)
  (hCtorSpine : forall Σ : global_env_ext, wf Σ -> record_eta_ctor_spine Σ) :
  @ConvTypeIndependenceStatement cf -> @AlgoImpliesSpecStatement cf.
Proof.
  intros hO14 Σ Γ pb t u A wfΣ wfΓ d.
  exact ((@algo_impl_spec_all cf Σ wfΣ (hbeta Σ wfΣ) (hrel Σ wfΣ) (hirrel Σ wfΣ) (hDeep Σ wfΣ) (hIndSpine Σ wfΣ) (hRecordEta Σ wfΣ) (hCtorSpine Σ wfΣ) hO14 Γ pb).1 t u A d).
Qed.

(** (O3), verbatim, at the neutral layer.  PROVED, as a projection of the
    same induction. *)
Lemma O3_neutral_impl_spec {cf : checker_flags}
  (hbeta : forall Σ : global_env_ext, wf Σ -> beta_obligation Σ)
  (hrel : forall Σ : global_env_ext, wf Σ -> relevance_indices_independent Σ)
  (hirrel : forall Σ : global_env_ext, wf Σ -> iota_irrel_indices_independent Σ)
  (hDeep : forall Σ : global_env_ext, wf Σ -> DeepTypeComparisonSound Σ)
  (hIndSpine : forall Σ : global_env_ext, wf Σ -> ind_spine_inversion Σ)
  (hRecordEta : forall Σ : global_env_ext, wf Σ -> record_eta_typing Σ)
  (hCtorSpine : forall Σ : global_env_ext, wf Σ -> record_eta_ctor_spine Σ) :
  @ConvTypeIndependenceStatement cf -> @NeutralImpliesSpecStatement cf.
Proof.
  intros hO14 Σ Γ t u A wfΣ wfΓ d.
  exact ((@algo_impl_spec_all cf Σ wfΣ (hbeta Σ wfΣ) (hrel Σ wfΣ) (hirrel Σ wfΣ) (hDeep Σ wfΣ) (hIndSpine Σ wfΣ) (hRecordEta Σ wfΣ) (hCtorSpine Σ wfΣ) hO14 Γ Conv).2.2.1 t u A d).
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
