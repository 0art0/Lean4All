(* Distributed under the terms of the MIT license. *)
(** * Record eta as a TYPING fact, and the shape of a constructor spine.

    Two independent items.  Sections 1 to 3 are about (O10) of
    Conversion/PCUICAlgoConv.v, section 4 about (O4); they share nothing but
    this file.

    ** (O10)'s [record_eta_typing]

    [Conversion/PCUICAlgoConvSound.v] proves the open statement (O10),
    [EtaRecordPairwiseStatement], modulo two hypotheses.  This file closes as
    much of the second of them,

      [record_eta_typing Σ := forall Γ p mdecl idecl cdecl pdecl univ args w,
         declared_projection Σ p mdecl idecl cdecl pdecl ->
         #|args| = mdecl.(ind_npars) ->
         Σ ;;; Γ |- w : mkApps (tInd p.(proj_ind) univ) args ->
         Σ ;;; Γ |- mkApps (tConstruct p.(proj_ind) 0 univ)
               (args ++ mapi (fun i _ => tProj (mkProjection p.(proj_ind)
                                                  mdecl.(ind_npars) i) w)
                         idecl.(ind_projs))
           : mkApps (tInd p.(proj_ind) univ) args],

    as this branch allows, and states the rest as two [Context] hypotheses.
    The statement is imported verbatim from [Conversion/PCUICAlgoConvSound.v]
    and discharged as [record_eta_typing_of], so it plugs straight into
    [record_eta_spine].

    ** What the proof needs, and how it is split

    The term whose typing is asked for is one application spine, so the proof
    is: type the head, type every argument, and walk down the head's type.
    Section 1 sets up that walk.  [prod_telescope Γ T l tys U] is the purely
    structural relation "the type [T], applied to the arguments [l], arrives
    at [U], and the domain each argument is consumed at is the corresponding
    entry of [tys]".  It has three constructors, and only [tProd] consumes an
    argument: a [tLetIn] is zeta-unfolded without consuming one, which is
    what makes the relation match [it_mkProd_or_LetIn] over a parameter
    context that has let-ins.  This is upstream's [typing_spine] of
    PCUICSpine.v with two differences: the argument typings are pulled OUT of
    the relation into a separate [All2], which is what lets the projection
    half below be proved here rather than assumed, and the cumulativity step
    is dropped, which makes [U] a function of [T] and [l] (see the note on
    [hRecordProjTelescope]).  The zeta-unfolding constructor carries the two
    typing premises that [cumul_zeta] asks for, since a [tLetIn] type is
    passed through by [type_Cumul] and there is no inversion for typing on
    this branch to recover them from.

    [type_mkApps_telescope] is then [type_App] iterated, and it is proved
    here.  Its one non-structural ingredient is the "paranoid" premise of
    [type_App], the sorting of the product being eliminated, which comes from
    validity; validity is conditional on this branch, so [validity_global] is
    a section hypothesis exactly as it is in (O2) of
    [Conversion/PCUICAlgoConvSound.v].

    Section 2 proves the projection half of the argument list outright: the
    [i]th argument after the parameters is [tProj (mkProjection ind npars i) w],
    the [i]th declared projection of [idecl] is [pd], and [type_Proj] types
    the former at [subst0 (w :: List.rev args) pd.(proj_type)@[univ]], which
    is the [i]th entry of the expected telescope.  Nothing is assumed for
    this: [declared_projection] at index [i] follows from
    [declared_projection] at [p] and [nth_error idecl.(ind_projs) i], and the
    premise [#|args| = ind_npars mdecl] is the one [type_Proj] itself wants.

    Section 3 assembles.  The head is typed by [type_Construct], whose
    [declared_constructor] premise is the first component of
    [declared_projection] and whose [consistent_instance_ext] premise comes
    from [ind_spine_inversion], the companion hypothesis of (O10).

    ** What is left

    Two hypotheses, both about the shape of the record constructor's type,
    and neither mentioning the eta-expanded term:

    - [hCtorParamTelescope]: the parameters [args] walk
      [type_of_constructor mdecl cdecl (ind, 0) univ] down to some [T], and
      each of them is typed at the domain it is consumed at.  Upstream this
      is the parameter half of the constructor's arity spine, reached through
      [PCUICArities.v] and [PCUICSpine.v]; its typing half is what
      [PCUICInductives.isType_mkApps_Ind_inv] gives, in the same form
      [PCUICValidityProj.v] assumes as [hIndParams].

    - [hRecordProjTelescope]: what is left of the constructor's type after
      the parameters is exactly the telescope of the projection types, and it
      ends at the record type [mkApps (tInd ind univ) args].  This is the
      content of the [on_projections] invariant of a record declaration, and
      upstream it is [PCUICInductives.declared_projections], an [Alli]
      induction over [ind_projs] rebuilding the single constructor's argument
      context one projection at a time; every step of it goes through
      [PCUICSpine.v].  It is also the only place [ind_indices idecl = []] and
      [#|ind_projs| = context_assumptions (cstr_args cdecl)] would be used.

    [hRecordProjTelescope] quantifies over the [T] the parameters arrive at,
    rather than taking it from [hCtorParamTelescope]'s existential.  That is
    not a strengthening: [prod_telescope] has no cumulativity step, so at
    every step the head of the type decides which constructor applies, and
    [T] is determined by the constructor type and [args].

    ** (O4)'s [hConstr], separately

    Section 4 has nothing to do with the above; it is the other half of this
    file.  Conversion/PCUICTypeShape.v reduces [hConstr] of
    Conversion/PCUICAlgoConvType.v ("a constructor spine is not a type") to
    [no_ctor_spine_type_at_sort], and that to the PAIR
    [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv].  Section 4
    replaces the pair by ONE hypothesis, [arity_reach_not_sort], and proves
    that the pair implies it, so nothing is strengthened.

    The observation is that the second of the two is only needed because
    [ind_arity_upto] closes a telescope over an inductive spine under
    conversion CHAINS and nothing else, so the [type_App] move of a
    constructor spine has to be performed from outside, by taking apart a
    [tProd] a chain happened to end at: that is an injectivity statement, and
    it is where the difficulty of [ind_arity_upto_tProd_inv] comes from.
    Putting that move inside the closure instead removes it.
    [arity_reach Γ T] is the closure of the telescopes over an inductive spine
    under exactly the two moves the rules make, conversion and instantiation
    of a head product, and the three constructors of [ctor_spine_type] map one
    to one onto its three constructors, so
    [ctor_spine_type_arity_reach] is a three-line induction.

    Two further points, both of which only weaken the assumption:

    - the conversion step of [arity_reach] keeps the SORT type index that
      [ct_conv] carries, where [cstep] of Conversion/PCUICSortRelevance.v
      allows an arbitrary one.  Both sides of a step are therefore types;

    - the base case is the bare SHAPE [it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)],
      with no declaration attached, exactly as [ind_arity] has it.  This is
      the one place where the family is larger than [ctor_spine_type] itself,
      and it is what makes the residue a statement about syntax and
      conversion rather than about typing.

    [arity_reach_not_sort] is PROVED, in PCUICInjectivity.v as
    [arity_reach_not_sort_of_inj], from the injectivity of the type
    constructors, Property 1 of Meven Lennon-Bertrand's "What Does It Take
    to Certify a Conversion Checker?" (FSCD 2025).  It stays a
    hypothesis here because that file is downstream of this one.

    What that proof needed is what this paragraph used to say was out of
    reach: an inversion of [cumulSpec0] at a right-hand side [tSort S],
    against which [cumul_Sym], [cumul_Trans] and every reduction rule whose
    contractum may be a sort can fire.  The injectivity assumption IS that
    inversion, restricted to two weak head NORMAL forms, and the restriction
    is what makes it assumable: a redex is not a normal form, so the rules
    that used to make the inversion hopeless cannot fire.  What section 4
    buys is unchanged and is what made the proof short: one statement instead
    of two, without the injectivity of [tProd].

    Nothing here is admitted and this file declares no axiom. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv
     PCUICSubslet PCUICSubstitution PCUICValidity PCUICValidityFull
     PCUICSortRelevance
     PCUICTypeShape PCUICAlgoConvSound
     PCUICIndSpine.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section RecordEta.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(* ========================================================================== *)
(** * 1. Walking down the type of an application spine                        *)
(* ========================================================================== *)

(** [prod_telescope Γ T l tys U]: applying a term of type [T] to the arguments
    [l] lands at type [U], and [tys] lists, in order, the domain each argument
    of [l] has to be typed at.  Only [tProd] consumes an argument; a [tLetIn]
    is unfolded and consumes none, so the relation follows an
    [it_mkProd_or_LetIn] over a context with let-ins.

    The argument typings are deliberately NOT part of the relation: they are
    supplied separately, as an [All2] against [tys], by
    [type_mkApps_telescope].  That is what lets section 2 prove the
    projection half of the spine while section 3 only assumes its shape. *)
Inductive prod_telescope (Γ : context) : term -> list term -> list term -> term -> Type :=
| pt_nil T : prod_telescope Γ T [] [] T

| pt_prod na A B a l tys U :
    prod_telescope Γ (B {0 := a}) l tys U ->
    prod_telescope Γ (tProd na A B) (a :: l) (A :: tys) U

(** The two premises are the ones [cumul_zeta] asks for.  They cannot be
    recovered from a typing of [tLetIn na a A t] itself: the only rule that
    can conclude a sorting of a [tLetIn] is [type_Cumul], and there is no
    inversion for typing on this branch. *)
| pt_letin na a A t s l tys U :
    lift_typing typing Σ Γ (j_vdef na a A) ->
    Σ ;;; Γ ,, vdef na a A |- t : tSort s ->
    prod_telescope Γ (t {0 := a}) l tys U ->
    prod_telescope Γ (tLetIn na a A t) l tys U.

(** Splitting a spine in two, used to put the parameters and the projections
    of the eta expansion end to end. *)
Lemma prod_telescope_app {Γ T l1 tys1 T' l2 tys2 U} :
  prod_telescope Γ T l1 tys1 T' ->
  prod_telescope Γ T' l2 tys2 U ->
  prod_telescope Γ T (l1 ++ l2) (tys1 ++ tys2) U.
Proof using Type.
  induction 1 as [?|? ? ? ? ? ? ? _ IH|? ? ? ? ? ? ? ? hj ht _ IH];
    cbn; intros h.
  - exact h.
  - constructor. now apply IH.
  - econstructor; [exact hj|exact ht|]. now apply IH.
Qed.

(** The two facts about the shape of the record constructor's type that this
    file does NOT prove, each as a NAMED statement so that a client can refer
    to it, in the style of [record_eta_typing] of
    Conversion/PCUICAlgoConvSound.v.  They are taken as section hypotheses
    below under the names [hCtorParamTelescope] and [hRecordProjTelescope],
    which is how the header comment refers to them.  They cannot be stated
    before the section because [prod_telescope] is a section-local inductive
    and so does not fix its [Σ] once it is discharged.

    [ctor_param_telescope]: the parameters [args] walk the constructor's type
    down to some [T], each typed at the domain it is consumed at.  Upstream
    this is the parameter part of the constructor's arity spine
    (PCUICArities.v, PCUICSpine.v), whose typing half is
    [PCUICInductives.isType_mkApps_Ind_inv]; PCUICValidityProj.v assumes the
    latter in its own form, as [hIndParams]. *)
Definition ctor_param_telescope : Type :=
  forall Γ p mdecl idecl cdecl pdecl univ args w,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = mdecl.(ind_npars) ->
    Σ ;;; Γ |- w : mkApps (tInd p.(proj_ind) univ) args ->
    ∑ ptys, ∑ T,
      prod_telescope Γ (type_of_constructor mdecl cdecl (p.(proj_ind), 0) univ)
        args ptys T
      × All2 (fun a A => Σ ;;; Γ |- a : A) args ptys.

(** [record_proj_telescope]: what is left of the constructor's type after the
    parameters is exactly the telescope of the stored projection types,
    instantiated at the record value [w], and it ends at the record type.
    This is the [on_projections] invariant of a record declaration; upstream
    it is [PCUICInductives.declared_projections].

    [T] is quantified rather than taken from [ctor_param_telescope]: since
    [prod_telescope] has no cumulativity step, the head of the type decides
    which of its three constructors applies at each step, so [T] is a function
    of the constructor's type and [args] and the two forms are equivalent. *)
Definition record_proj_telescope : Type :=
  forall Γ p mdecl idecl cdecl pdecl univ args w ptys T,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = mdecl.(ind_npars) ->
    Σ ;;; Γ |- w : mkApps (tInd p.(proj_ind) univ) args ->
    prod_telescope Γ (type_of_constructor mdecl cdecl (p.(proj_ind), 0) univ)
      args ptys T ->
    prod_telescope Γ T
      (mapi (fun i (_ : projection_body) =>
               tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) w)
            idecl.(ind_projs))
      (mapi (fun i pd => subst0 (w :: List.rev args) pd.(proj_type)@[univ])
            idecl.(ind_projs))
      (mkApps (tInd p.(proj_ind) univ) args).

(** This section used to take [PCUICValidity.ValidityProjStatement], the sort
    of a PROJECTION's instantiated type from the scrutinee's typing, because
    [type_Proj] carries the typing of its conclusion type and this file BUILDS
    projection typings rather than transporting them.  It does not any more,
    and the reason is that the sort is ALREADY IN THE TELESCOPE: a projection's
    instantiated type is the DOMAIN of the product the record constructor's
    type presents at that step, that product is sorted by validity, which is a
    theorem of this branch, and [PCUICValidity.inversion_Prod_dom] reads the
    domain's sort off it.  So the walk down the telescope produces the sorts it
    needs as it goes, and [type_Proj] applies without anything being assumed.
    Section 129 of TO_REVIEW.md; what it buys is that (G6) leaves the census
    altogether, since the same walk PROVES [ValidityProjStatement] below. *)

Local Definition gv : validity_global Σ := validity_global_of (wfΣ := wfΣ).

(** [type_App] and [type_Cumul] iterated along a [prod_telescope].

    The argument hypothesis is CONDITIONAL: each argument has to be typable at
    its entry of the telescope ONCE that entry is known to be sorted.  That is
    what the walk can offer, and offering it is the point.  At an assumption
    step the head is typed at [tProd na A B], validity sorts that product, and
    [inversion_Prod_dom] reads off the sort of [A]; so the walk hands the sort
    to the caller rather than asking for the typing outright.  A caller whose
    arguments are typed unconditionally weakens its [All2] and loses nothing.

    The sorts are returned as well.  They are what makes
    [validity_proj_of_telescopes] below possible: a projection's instantiated
    type is one of these entries. *)
Lemma type_mkApps_telescope_all {Γ f T l tys U} :
  Σ ;;; Γ |- f : T ->
  prod_telescope Γ T l tys U ->
  All2 (fun a A => (∑ s, Σ ;;; Γ |- A : tSort s) -> Σ ;;; Γ |- a : A) l tys ->
  (Σ ;;; Γ |- mkApps f l : U)
  × All (fun A => ∑ s, Σ ;;; Γ |- A : tSort s) tys.
Proof using wfΣ.
  intros hf sp.
  induction sp as [?|? ? ? ? ? ? ? sp IH|? ? ? ? s ? ? ? hj ht sp IH] in f, hf |- *.
  - intros _. split; [exact hf|constructor].
  - intros hall. depelim hall.
    destruct (validity_mod gv hf) as (_ & s & hs & _). cbn in hs.
    pose proof (hdom := inversion_Prod_dom hs).
    pose proof (ha := t hdom).
    destruct (IH (tApp f a) (type_App Σ Γ f na A B s a hs hf ha) hall)
      as [happ hsorts].
    split; [exact happ|constructor; [exact hdom|exact hsorts]].
  - intros hall. apply IH; [|assumption].
    eapply type_Cumul; [exact hf| |].
    + exact (substitution_let (Γ := Γ) ht).
    + exact (@cumul_zeta cf typing Σ Γ Cumul _ _ _ _ (tSort s) _ hj ht
               (type_Sort Σ _ s (typing_wf_local ht) (typing_wf_sort wfΣ ht))).
Qed.

(** The unconditional form, for a caller that has its arguments typed. *)
Lemma type_mkApps_telescope {Γ f T l tys U} :
  Σ ;;; Γ |- f : T ->
  prod_telescope Γ T l tys U ->
  All2 (fun a A => Σ ;;; Γ |- a : A) l tys ->
  Σ ;;; Γ |- mkApps f l : U.
Proof using wfΣ.
  intros hf sp hall.
  refine (fst (type_mkApps_telescope_all hf sp _)).
  eapply All2_impl; [exact hall|]. intros ? ? h _. exact h.
Qed.

(* ========================================================================== *)
(** * 2. The projection half of the spine, proved                             *)
(* ========================================================================== *)

(** [mapi] over one list on both sides: an [Alli] transposes to an [All2].
    The [All3] counterpart is [Alli_mapi_rec_All3] of
    Conversion/PCUICAlgoConvSound.v. *)
Lemma Alli_mapi_rec_All2 {A} {f g : nat -> A -> term} {R : term -> term -> Type}
  {n} {l : list A} :
  Alli (fun i x => R (f i x) (g i x)) n l ->
  All2 R (mapi_rec f l n) (mapi_rec g l n).
Proof using Type.
  induction 1; cbn; constructor; auto.
Qed.

(** Each projection of the record value is typed at the corresponding entry of
    the projection telescope.  This is [type_Proj], once per projection; the
    [declared_projection] it needs at index [i] is the one at [p] with the
    [nth_error] into [ind_projs] replaced. *)
Lemma type_projections {Γ p mdecl idecl cdecl pdecl univ args w} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- w : mkApps (tInd p.(proj_ind) univ) args ->
  All2 (fun a A => (∑ s, Σ ;;; Γ |- A : tSort s) -> Σ ;;; Γ |- a : A)
    (mapi (fun i (_ : projection_body) =>
             tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) w)
          idecl.(ind_projs))
    (mapi (fun i pd => subst0 (w :: List.rev args) pd.(proj_type)@[univ])
          idecl.(ind_projs)).
Proof using wfΣ.
  intros hd hlen hw.
  unfold mapi. apply Alli_mapi_rec_All2.
  apply forall_nth_error_Alli. intros i pd hi. cbn [Nat.add].
  assert (hd' : declared_projection Σ
                  (mkProjection p.(proj_ind) mdecl.(ind_npars) i)
                  mdecl idecl cdecl pd).
  { split; [|split].
    - exact (proj1 hd).
    - exact hi.
    - reflexivity. }
  intros [sp hsp].
  exact (type_Proj _ _ _ _ _ mdecl idecl cdecl pd args sp hd' hw hlen hsp).
Qed.

(* ========================================================================== *)
(** * 3. Record eta for typing                                                *)
(* ========================================================================== *)

(** Spine inversion at an inductive application.  This is the OTHER hypothesis
    (O10) is parked on in Conversion/PCUICAlgoConvSound.v; PCUICIndSpine.v
    proves it from validity, and Conversion/PCUICConvAssembly.v supplies it
    here.  Only its [consistent_instance_ext] half is used, for the
    [type_Construct] premise of the same name. *)
Context (hIndSpine : PCUICAlgoConvSound.ind_spine_inversion Σ).

(** The two named statements above, taken as hypotheses.  The names are the
    ones the header comment of this file uses. *)
Context (hCtorParamTelescope : ctor_param_telescope)
        (hRecordProjTelescope : record_proj_telescope).

(** The whole walk, in the form both clients below read off: the eta expansion
    is typed AND every entry of the telescope is sorted. *)
Lemma record_eta_walk {Γ p mdecl idecl cdecl pdecl univ args w} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- w : mkApps (tInd p.(proj_ind) univ) args ->
  ∑ ptys,
    (Σ ;;; Γ |- mkApps (tConstruct p.(proj_ind) 0 univ)
                 (args ++ mapi (fun i (_ : projection_body) =>
                                  tProj (mkProjection p.(proj_ind)
                                           mdecl.(ind_npars) i) w)
                               idecl.(ind_projs))
       : mkApps (tInd p.(proj_ind) univ) args)
    × All (fun A => ∑ s, Σ ;;; Γ |- A : tSort s)
        (ptys ++ mapi (fun i pd => subst0 (w :: List.rev args)
                                     pd.(proj_type)@[univ])
                      idecl.(ind_projs)).
Proof using wfΣ hIndSpine hCtorParamTelescope hRecordProjTelescope.
  intros hd hlen hw.
  destruct (hIndSpine Γ p.(proj_ind) univ args mdecl idecl w
              (proj1 (proj1 hd)) hw) as [hcu _].
  destruct (hCtorParamTelescope Γ p mdecl idecl cdecl pdecl univ args w hd hlen hw)
    as (ptys & T & hpar & hargs).
  exists ptys.
  eapply type_mkApps_telescope_all.
  - eapply type_Construct;
      [exact (typing_wf_local hw)|exact (proj1 hd)|exact hcu].
  - eapply prod_telescope_app; [exact hpar|].
    exact (hRecordProjTelescope Γ p mdecl idecl cdecl pdecl univ args w ptys T
             hd hlen hw hpar).
  - apply All2_app.
    + eapply All2_impl; [exact hargs|]. intros ? ? h _. exact h.
    + exact (type_projections hd hlen hw).
Qed.

(** (O10)'s second hypothesis, [record_eta_typing] of
    Conversion/PCUICAlgoConvSound.v, verbatim. *)
Theorem record_eta_typing_of : record_eta_typing Σ.
Proof using wfΣ hIndSpine hCtorParamTelescope hRecordProjTelescope.
  intros Γ p mdecl idecl cdecl pdecl univ args w hd hlen hw.
  destruct (record_eta_walk hd hlen hw) as (ptys & hty & _).
  exact hty.
Qed.

(** [PCUICValidity.ValidityProjStatement], (G6), PROVED.  It was the last
    thing eight files of Conversion/ assumed about projections, and it is one
    entry of the same walk: the projection [p] points at [pdecl] by its own
    [nth_error], so the type [type_Proj] concludes at is the entry of the
    projection telescope at that index, and the walk has just sorted every
    entry.  Nothing here is new debt: it runs on the two telescope facts this
    file already takes and on validity, which is a theorem.

    This is what breaks the loop recorded in section 128 of TO_REVIEW.md.
    [ValidityProjStatement] used to be discharged only from
    [IndParamsStatement], which is [telescope_chain_app], which the notes
    proposed to discharge from (O8), which assumed [ValidityProjStatement]. *)
Theorem validity_proj_of_telescopes : ValidityProjStatement Σ.
Proof using wfΣ hIndSpine hCtorParamTelescope hRecordProjTelescope.
  intros Γ p c u mdecl idecl cdecl pdecl args wfΓ hd hc _ hlen.
  destruct (record_eta_walk hd hlen hc) as (ptys & _ & hsorts).
  apply All_app in hsorts as [_ hprojs].
  assert (hnth : nth_error
                   (mapi (fun i pd => subst0 (c :: List.rev args)
                            pd.(proj_type)@[u]) idecl.(ind_projs))
                   p.(proj_arg)
                 = Some (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])).
  { rewrite nth_error_mapi.
    destruct hd as (_ & hnthp & _). cbn in hnthp. now rewrite hnthp. }
  destruct (nth_error_all hnth hprojs) as [s hs].
  exact (has_sort_isType s hs).
Qed.

End RecordEta.

(* ========================================================================== *)
(** * 4. (O4)'s [hConstr]: the two residual hypotheses of                     *)
(*       Conversion/PCUICTypeShape.v replaced by one                          *)
(*                                                                            *)
(*  See the block comment at the head of this file, section "(O4)".           *)
(* ========================================================================== *)

Section CtorSpineShape.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** One [Cumul] conversion step BETWEEN TYPES.  This file made that
    restriction locally first, on the observation that [ct_conv], the only rule
    of [ctor_spine_type] that converts, always carries a SORT index, its two
    sides being types.  [cstep] of Conversion/PCUICSortRelevance.v now carries
    the same index for the same reason, so the two coincide and the conversion
    below is the identity; the name is kept because the statements of this file
    read better with it. *)
Definition sort_cstep (Γ : context) (X Y : term) : Type :=
  ∑ s, @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s).

Lemma sort_cstep_cstep {Γ X Y} : sort_cstep Γ X Y -> cstep Σ Γ X Y.
Proof using Type. intros [s h]. exists s. exact h. Qed.

(** The terms reachable from a telescope over an inductive spine by the two
    moves the typing rules make on a constructor spine: converting at a sort,
    and instantiating a head product.

    This is [ind_arity_upto] of Conversion/PCUICTypeShape.v with the product
    instantiation moved INSIDE the closure instead of being demanded of it
    from outside.  That is the whole point: [ind_arity_upto] has to reach into
    a chain that ended at a [tProd] and take that product apart, which is what
    [ind_arity_upto_tProd_inv] assumes; here the instantiation is one more
    constructor and there is nothing to invert. *)
Inductive arity_reach (Γ : context) : term -> Type :=
| ar_arity Δ ind u l :
    arity_reach Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
| ar_step X Y :
    arity_reach Γ X -> sort_cstep Γ X Y -> arity_reach Γ Y
(** As in [ctor_spine_type], the argument's typing and the product's sort are
    carried: every construction of this family has them, and carrying them
    makes the family smaller and so [arity_reach_not_sort] weaker. *)
| ar_app na A B a s :
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    arity_reach Γ (tProd na A B) -> arity_reach Γ (B {0 := a}).

(** The single residue. *)
Definition arity_reach_not_sort : Type :=
  forall (Γ : context) (S : sort), arity_reach Γ (tSort S) -> False.

(** The three constructors of [ctor_spine_type] map one to one onto the three
    of [arity_reach]; [ct_decl] goes through [ind_arity_type_of_constructor],
    which Conversion/PCUICTypeShape.v proves outright. *)
Lemma ctor_spine_type_arity_reach {Γ T} :
  ctor_spine_type Σ Γ T -> arity_reach Γ T.
Proof using wfΣ.
  induction 1 as [ind i u mdecl idecl cdecl declc
                 |na A B a s hprodty ha c IH|A B s c IH hc].
  - destruct (ind_arity_type_of_constructor (u := u) declc) as [Δ [ind' [u' [l e]]]].
    rewrite e. apply ar_arity.
  - eapply ar_app; [exact hprodty|exact ha|exact IH].
  - eapply ar_step; [exact IH|]. exists s. exact hc.
Qed.

Theorem no_ctor_spine_type_at_sort_from_reach :
  arity_reach_not_sort -> no_ctor_spine_type_at_sort Σ.
Proof using wfΣ.
  intros h Γ S c. exact (h Γ S (ctor_spine_type_arity_reach c)).
Qed.

(** (O4)'s [hConstr], from the one hypothesis. *)
Theorem no_constructor_at_sort_from_reach :
  arity_reach_not_sort ->
  forall (Γ : context) i k u args S,
    Σ ;;; Γ |- mkApps (tConstruct i k u) args : tSort S -> False.
Proof using wfΣ.
  intros h.
  exact (no_constructor_at_sort_from (no_ctor_spine_type_at_sort_from_reach h)).
Qed.

(** (O4)'s [hCoFixTy], from the SAME hypothesis.  A bare [tCoFix] is not an
    application, so [type_App] cannot conclude at one and only [type_CoFix]
    and [type_Cumul] are left; those are [ar_arity] and [ar_step], and the
    [ar_arity] shape of the definition's own type is what [wf_cofixpoint]
    pins, [wf_cofixpoint_ind_arity] of Conversion/PCUICTypeShape.v.  So no
    hypothesis beyond [arity_reach_not_sort] is needed, and in particular
    [ar_app] is never used here. *)
Lemma cofix_type_arity_reach {Γ T} : cofix_type Σ Γ T -> arity_reach Γ T.
Proof using Type.
  induction 1 as [mfix idx decl hnth hwf|A B s c IH hc].
  - destruct (wf_cofixpoint_ind_arity hwf hnth) as [Δ [ind [u [l e]]]].
    rewrite e. apply ar_arity.
  - eapply ar_step; [exact IH|]. exists s. exact hc.
Qed.

Theorem no_cofix_at_sort_from_reach :
  arity_reach_not_sort ->
  forall (Γ : context) mfix idx S,
    Σ ;;; Γ |- tCoFix mfix idx : tSort S -> False.
Proof using Type.
  intros h Γ mfix idx S H.
  exact (h Γ S (cofix_type_arity_reach (typing_cofix_type H mfix idx eq_refl))).
Qed.

(** The replacement is not a strengthening: [arity_reach] lands inside
    [ind_arity_upto] as soon as [ind_arity_upto_tProd_inv] is available, so
    the pair of hypotheses of Conversion/PCUICTypeShape.v implies the single
    one above. *)
(** [ind_arity_upto_tProd_inv] is PCUICIndSpine's [telescope_chain_app] at an
    inductive codomain, and now that [ct_app], [ar_app] and [cs_app] carry the
    argument's typing the two really are the same statement: the [a] is no
    longer arbitrary, which is the only thing that separated them.

    [telescope_chain_app] gives a spine step and a chain to [B {0 := a}];
    [arity_spine_ind_concl] says that running a spine down a telescope over an
    inductive application lands at a telescope over the SAME inductive
    application, which is exactly what [ind_arity_upto] asks for.  So this
    assumption is not one: it is a consequence of one the development already
    makes. *)
Theorem ind_arity_upto_tProd_inv_of_telescope (h : telescope_chain_app Σ) :
  @ind_arity_upto_tProd_inv cf Σ.
Proof using wfΣ.
  intros Γ na A B a s hprodty ha [Δ [ind [u [l ch]]]].
  destruct (h Γ Δ (mkApps (tInd ind u) l) na A B s a
              (rigid_concl_ind ind u l) ch hprodty ha) as [T1 [sp ch1]].
  destruct (arity_spine_ind_concl Δ sp) as [Δ' [l' [-> _]]].
  exists Δ', ind, u, l'. exact ch1.
Qed.

Lemma arity_reach_ind_arity_upto (hprod : @ind_arity_upto_tProd_inv cf Σ) {Γ T} :
  arity_reach Γ T -> @ind_arity_upto cf Σ Γ T.
Proof using Type.
  induction 1 as [Δ ind u l|X Y c IH st|na A B a s hprodty ha c IH].
  - exists Δ, ind, u, l. apply chain_nil.
  - destruct IH as [Δ [ind [u [l ch]]]]. exists Δ, ind, u, l.
    eapply chain_snoc; [exact ch|]. exact (sort_cstep_cstep st).
  - exact (hprod Γ na A B a s hprodty ha IH).
Qed.

Theorem arity_reach_not_sort_of :
  @ind_arity_upto_not_sort cf Σ -> @ind_arity_upto_tProd_inv cf Σ ->
  arity_reach_not_sort.
Proof using Type.
  intros hns hprod Γ S c.
  exact (hns Γ S (arity_reach_ind_arity_upto hprod c)).
Qed.

(** The same, at the fact the development already assumes.  Of the two inputs
    to [arity_reach_not_sort_of], one is now a consequence: only
    [ind_arity_upto_not_sort] is left, and it is about SORTS, not about
    products.  So the two no-confusion facts this family was reduced to are
    one fact plus an instance of [telescope_chain_app]. *)
Theorem arity_reach_not_sort_of_telescope :
  @ind_arity_upto_not_sort cf Σ -> telescope_chain_app Σ -> arity_reach_not_sort.
Proof using wfΣ.
  intros hns h.
  exact (arity_reach_not_sort_of hns (ind_arity_upto_tProd_inv_of_telescope h)).
Qed.

End CtorSpineShape.
