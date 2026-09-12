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

    What is NOT done: [arity_reach_not_sort] is not proved, and this file does
    not claim it is within reach.  Reading the last step of a derivation of
    [arity_reach Γ (tSort S)] backwards needs an inversion of [cumulSpec0] at
    a right-hand side [tSort S], and the rules that can fire there include
    [cumul_Sym], [cumul_Trans] and every reduction rule whose contractum may
    be a sort.  That is the confluence and no-confusion layer that section 8
    of Conversion/PCUICSortRelevance.v already identifies as this branch's
    missing one, and [arity_reach_not_sort] belongs to it.  What section 4
    does is make the assumption smaller: one statement instead of two, without
    the injectivity of [tProd].

    Nothing here is admitted and this file declares no axiom. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv
     PCUICSubslet PCUICSubstitution PCUICValidity PCUICSortRelevance
     PCUICTypeShape PCUICAlgoConvSound
     PCUICNormal PCUICInduction PCUICOpenStatementsCore
     PCUICIndSpine.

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

(** Validity, which this branch parks behind [validity_global] (PCUICValidity.v),
    is what supplies the "paranoid" sorting premise of [type_App]. *)
Context (gv : validity_global Σ).

(** [type_App] and [type_Cumul] iterated along a [prod_telescope]. *)
Lemma type_mkApps_telescope {Γ f T l tys U} :
  Σ ;;; Γ |- f : T ->
  prod_telescope Γ T l tys U ->
  All2 (fun a A => Σ ;;; Γ |- a : A) l tys ->
  Σ ;;; Γ |- mkApps f l : U.
Proof using wfΣ gv.
  intros hf sp.
  induction sp as [?|? ? ? ? ? ? ? sp IH|? ? ? ? s ? ? ? hj ht sp IH] in f, hf |- *.
  - intros _. exact hf.
  - intros hall. depelim hall.
    cbn [mkApps]. apply IH; [|assumption].
    destruct (validity_mod gv hf) as (_ & s & hs & _). cbn in hs.
    eapply type_App; [exact hs|exact hf|assumption].
  - intros hall. apply IH; [|assumption].
    eapply type_Cumul; [exact hf| |].
    + exact (substitution_let (Γ := Γ) ht).
    + exact (@cumul_zeta cf typing Σ Γ Cumul _ _ _ _ (tSort s) hj ht).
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
  All2 (fun a A => Σ ;;; Γ |- a : A)
    (mapi (fun i (_ : projection_body) =>
             tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) w)
          idecl.(ind_projs))
    (mapi (fun i pd => subst0 (w :: List.rev args) pd.(proj_type)@[univ])
          idecl.(ind_projs)).
Proof using Type.
  intros hd hlen hw.
  unfold mapi. apply Alli_mapi_rec_All2.
  apply forall_nth_error_Alli. intros i pd hi. cbn [Nat.add].
  eapply (type_Proj _ _ _ _ _ mdecl idecl cdecl); [|exact hw|exact hlen].
  split; [|split].
  - exact (proj1 hd).
  - exact hi.
  - reflexivity.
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

(** (O10)'s second hypothesis, [record_eta_typing] of
    Conversion/PCUICAlgoConvSound.v, verbatim. *)
Theorem record_eta_typing_of : record_eta_typing Σ.
Proof using wfΣ gv hIndSpine hCtorParamTelescope hRecordProjTelescope.
  intros Γ p mdecl idecl cdecl pdecl univ args w hd hlen hw.
  destruct (hIndSpine Γ p.(proj_ind) univ args mdecl idecl w
              (proj1 (proj1 hd)) hw) as [hcu _].
  destruct (hCtorParamTelescope Γ p mdecl idecl cdecl pdecl univ args w hd hlen hw)
    as (ptys & T & hpar & hargs).
  eapply type_mkApps_telescope.
  - eapply type_Construct;
      [exact (typing_wf_local hw)|exact (proj1 hd)|exact hcu].
  - eapply prod_telescope_app; [exact hpar|].
    exact (hRecordProjTelescope Γ p mdecl idecl cdecl pdecl univ args w ptys T
             hd hlen hw hpar).
  - apply All2_app; [exact hargs|].
    exact (type_projections hd hlen hw).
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

(** One [Cumul] conversion step BETWEEN TYPES.  [cstep] of
    Conversion/PCUICSortRelevance.v allows an arbitrary type index; [ct_conv],
    the only rule of [ctor_spine_type] that converts, always carries a SORT
    index, since the two sides of it are types.  Keeping that index is free
    and makes every hypothesis below weaker. *)
Definition sort_cstep (Γ : context) (X Y : term) : Type :=
  ∑ s, @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s).

Lemma sort_cstep_cstep {Γ X Y} : sort_cstep Γ X Y -> cstep Σ Γ X Y.
Proof using Type. intros [s h]. exists (tSort s). exact h. Qed.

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
    (* the telescope's own typing, carried for the reason [ar_app] carries the
       argument's, and for a further one: with it the ZETA steps of the
       telescope can be BUILT, by [cumul_zeta], instead of assumed through the
       reduction half of Property 1.  Section 125 of TO_REVIEW.md. *)
    (∑ Ty, Σ ;;; Γ |- it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l) : Ty) ->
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
  induction 1 as [ind i u mdecl idecl cdecl declc hTy
                 |na A B a s hprodty ha c IH|A B s c IH hc].
  - destruct (ind_arity_type_of_constructor (u := u) declc) as [Δ [ind' [u' [l e]]]].
    rewrite e in hTy |- *. exact (ar_arity _ _ _ _ _ hTy).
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
  induction 1 as [mfix idx decl hnth hwf hTy|A B s c IH hc].
  - destruct (wf_cofixpoint_ind_arity hwf hnth) as [Δ [ind [u [l e]]]].
    rewrite e in hTy |- *. exact (ar_arity _ _ _ _ _ hTy).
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
(** [ind_arity_upto_tProd_inv] was derived HERE, from PCUICIndSpine's
    [telescope_chain_app] at an inductive codomain.  It no longer can be, and
    the reason is instructive rather than a loss: that statement now carries
    the telescope's own typing, because its conclusion BUILDS an [arity_spine]
    and the spine's steps need typing at the telescope's binders (section 118
    of TO_REVIEW.md).  [ind_arity_upto] has no typing to give: its telescope
    comes from [ar_arity], whose telescope is arbitrary, and [ar_step] moves
    along a [cstep], which carries no typing of its endpoints.

    So the two readings of injectivity of [tProd] down a telescope part
    company: the SPINE reading, which needs the typing and whose consumers
    have it, and the SHAPE reading, which needs none and is all
    [ind_arity_upto_tProd_inv] asks for.  Both are now derived from Property 1
    rather than assumed, in PCUICConstructSpine.v, as
    [PCUICIndSpine.telescope_chain_app_of_inj] and, in section 5 below,
    [ind_arity_upto_tProd_inv_of_inj]; the second gives
    [arity_reach_not_sort_of_inj], which is what
    [arity_reach_not_sort_of_telescope] used to give here. *)

Lemma arity_reach_ind_arity_upto (hprod : @ind_arity_upto_tProd_inv cf Σ) {Γ T} :
  arity_reach Γ T -> @ind_arity_upto cf Σ Γ T.
Proof using Type.
  induction 1 as [Δ ind u l hTy|X Y c IH st|na A B a s hprodty ha c IH].
  - exists Δ, ind, u, l. split; [exact hTy|apply chain_nil].
  - destruct IH as [Δ [ind [u [l [hTel ch]]]]]. exists Δ, ind, u, l.
    split; [exact hTel|].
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

(** Of the two inputs to [arity_reach_not_sort_of], one is a consequence of
    Property 1: section 5 below discharges BOTH, the product one by
    [ind_arity_upto_tProd_inv_of_inj] and the sort one by
    [ind_arity_upto_not_sort_of_inj], so [arity_reach_not_sort] costs Property
    1 and its reduction half and nothing else. *)

End CtorSpineShape.

(* ========================================================================== *)
(** * 5. The SHAPE reading of injectivity of [tProd] down a telescope        *)
(*                                                                            *)
(*  [ind_arity_upto_tProd_inv] of Conversion/PCUICTypeShape.v, and with it the *)
(*  single residue above, PROVED from Property 1 and its reduction half.       *)
(*  Section 4 reduced the constructor-spine family to                         *)
(*  [ind_arity_upto_not_sort] plus that inversion, and NEITHER is assumed any  *)
(*  more: both are proved below from the head view, the inversion by reducing  *)
(*  and reading the product case, the sort one by reducing and finding the off  *)
(*  diagonal.                                                                 *)
(*                                                                            *)
(*  This is HERE, and not next to the rest of Property 1's consequences,       *)
(*  because the earliest consumer of [arity_reach_not_sort] is                 *)
(*  Conversion/PCUICAlgoConvType.v, which is upstream of                       *)
(*  Conversion/PCUICWhnfTypeShape.v where the statement used to sit.  Section  *)
(*  121 of TO_REVIEW.md records the move, and section 125 the removal of the   *)
(*  reduction half, which is why this section no longer takes                   *)
(*  [relevance_exclusive].                                                     *)
(* ========================================================================== *)

Section ShapeOfInj.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hinj : ChainTypeConstructorsInj Σ).

(** [telescope_whred_shape], which brought a telescope to its weak head normal
    form so that the head view could be applied to it, is GONE with the
    reduction half it served: the induction below peels the telescope's
    outermost declaration instead, so the source is a product, a let-in or the
    codomain on the nose at every step and never has to be reduced.  Section
    125 of TO_REVIEW.md records the removal. *)

(** The other side of the head view's off diagonal: neither a product nor an
    applied inductive chain-converts to a SORT.  These are the two shapes the
    peeling exposes, so together they refute [ind_arity_upto] at a sort. *)
Lemma no_chain_tProd_tSort {Γ na A B S} :
  Chain Σ Γ (tProd na A B) (tSort S) -> False.
Proof using wfΣ hinj.
  intros ch.
  destruct (hinj Γ _ _ (whnf_tProd _ _ _ _ _) (whnf_tSort _ _ _) ch)
    as [[[hs | hp] | hi] | [_ w']].
  - destruct hs as (s0 & s0' & e1 & _). discriminate e1.
  - destruct hp as (na1 & na2 & A1 & A2 & B1 & B2 & s1 & s2 & _ & e2 & _).
    discriminate e2.
  - destruct hi as (i & v & v' & args & args' & e1 & _).
    exact (mkApps_tInd_not_tProd (eq_sym e1)).
  - exact (whne_tSort_False w').
Qed.

Lemma no_chain_ind_tSort {Γ ind u l S} :
  Chain Σ Γ (mkApps (tInd ind u) l) (tSort S) -> False.
Proof using wfΣ hinj.
  intros ch.
  destruct (hinj Γ _ _ (whnf_tInd _ _ _ _ _) (whnf_tSort _ _ _) ch)
    as [[[hs | hp] | hi] | [w _]].
  - destruct hs as (s0 & s0' & e1 & _).
    destruct (mkApps_nisApp e1 eq_refl) as [e' _]. discriminate e'.
  - destruct hp as (na1 & na2 & A1 & A2 & B1 & B2 & s1 & s2 & _ & e2 & _).
    discriminate e2.
  - destruct hi as (i & v & v' & args & args' & _ & e2 & _).
    destruct (mkApps_nisApp (eq_sym e2) eq_refl) as [e' _]. discriminate e'.
  - exact (whne_tInd_False w).
Qed.

(** The SHAPE reading, from Property 1 ALONE.  It used the reduction half, to
    bring the telescope to a weak head normal form before the head view could
    apply; the reduction that did was zeta at each definition of the telescope
    and nothing else, and a zeta step is [cumul_zeta], whose premises are the
    let's own judgement and ANY typing of its body.  So the telescope's typing,
    which [ind_arity_upto] now carries, does the same work.  Section 125 of
    TO_REVIEW.md records the trade.

    The induction peels the outermost declaration: an ASSUMPTION exposes the
    product the step goes through, the EMPTY telescope is refuted against the
    product, and a DEFINITION zeta-steps and recurses. *)
Theorem ind_arity_upto_tProd_inv_of_inj : @ind_arity_upto_tProd_inv cf Σ.
Proof using wfΣ hinj.
  intros Γ na A B a s hprodty ha [Δ [ind [u [l [hTel ch]]]]].
  revert Γ l na A B a s hprodty ha hTel ch.
  induction Δ using ctx_length_rev_ind; intros Γ' l na A B a s hprodty ha hTel ch.
  - cbn in ch.
    exact (False_rect _ (rigid_concl_no_chain_tProd (wfΣ := wfΣ) hinj
                           (rigid_concl_ind ind u l) ch)).
  - rename Γ into Δ. rename X into IH.
    destruct hTel as [Ty hTy].
    rewrite it_mkProd_or_LetIn_app in hTy, ch.
    destruct d as [nd [bd|] td]; cbn in hTy, ch.
    + (* a definition: zeta-step the chain and the typing, and recurse *)
      pose proof (inversion_LetIn_judge hTy) as hj.
      destruct (inversion_LetIn_body hTy) as [Dty hD].
      assert (chz : Chain Σ Γ'
                      ((it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)) {0 := bd})
                      (tProd na A B)).
      { eapply chain_cons; [|exact ch]. exists (Dty {0 := bd}).
        exact (cumul_Sym typing Σ Γ' Cumul _ _ _
                 (cumul_zeta typing Σ Γ' Conv nd td _ bd Dty hj hD)). }
      assert (hTz : ∑ Ty', Σ ;;; Γ' |-
                      (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)) {0 := bd} : Ty')
        by (exists (Dty {0 := bd}); exact (substitution_let hD)).
      unfold subst1 in chz, hTz.
      rewrite subst_it_mkProd_or_LetIn, subst_mkApps in chz.
      rewrite subst_it_mkProd_or_LetIn, subst_mkApps in hTz.
      cbn in chz, hTz. rewrite Nat.add_0_r in chz. rewrite Nat.add_0_r in hTz.
      exact (IH (subst_context [bd] 0 Δ) ltac:(len; lia) _
                (map (subst [bd] #|Δ|) l) na A B a s hprodty ha hTz chz).
    + (* an assumption: the head view's product case is the step *)
      destruct (chain_tProd_step (wfΣ := wfΣ) hinj ch ha) as [hatd ch1].
      destruct (inversion_Prod_codom hTy) as [s2 hD].
      exists (subst_context [a] 0 Δ), ind, u, (map (subst [a] #|Δ|) l).
      unfold subst1 in ch1.
      rewrite subst_it_mkProd_or_LetIn, subst_mkApps in ch1.
      cbn in ch1. rewrite Nat.add_0_r in ch1.
      split; [|exact ch1].
      exists (tSort s2).
      pose proof (substitution0 (T := tSort s2) hD hatd) as hsub.
      unfold subst1 in hsub.
      rewrite subst_it_mkProd_or_LetIn, subst_mkApps in hsub.
      cbn in hsub. rewrite Nat.add_0_r in hsub. exact hsub.
Qed.

(** The other input to [arity_reach_not_sort_of], and the same induction: a
    telescope over an applied inductive does not chain-convert to a SORT.  Both
    shapes the peeling exposes are refuted above, the target being already weak
    head normal. *)
Theorem ind_arity_upto_not_sort_of_inj : @ind_arity_upto_not_sort cf Σ.
Proof using wfΣ hinj.
  intros Γ S [Δ [ind [u [l [hTel ch]]]]].
  revert Γ l hTel ch.
  induction Δ using ctx_length_rev_ind; intros Γ' l hTel ch.
  - cbn in ch. exact (no_chain_ind_tSort ch).
  - rename Γ into Δ. rename H into IH.
    destruct hTel as [Ty hTy].
    rewrite it_mkProd_or_LetIn_app in hTy, ch.
    destruct d as [nd [bd|] td]; cbn in hTy, ch.
    + pose proof (inversion_LetIn_judge hTy) as hj.
      destruct (inversion_LetIn_body hTy) as [Dty hD].
      assert (chz : Chain Σ Γ'
                      ((it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)) {0 := bd})
                      (tSort S)).
      { eapply chain_cons; [|exact ch]. exists (Dty {0 := bd}).
        exact (cumul_Sym typing Σ Γ' Cumul _ _ _
                 (cumul_zeta typing Σ Γ' Conv nd td _ bd Dty hj hD)). }
      assert (hTz : ∑ Ty', Σ ;;; Γ' |-
                      (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)) {0 := bd} : Ty')
        by (exists (Dty {0 := bd}); exact (substitution_let hD)).
      unfold subst1 in chz, hTz.
      rewrite subst_it_mkProd_or_LetIn, subst_mkApps in chz.
      rewrite subst_it_mkProd_or_LetIn, subst_mkApps in hTz.
      cbn in chz, hTz. rewrite Nat.add_0_r in chz. rewrite Nat.add_0_r in hTz.
      exact (IH (subst_context [bd] 0 Δ) ltac:(len; lia) _
                (map (subst [bd] #|Δ|) l) hTz chz).
    + exact (no_chain_tProd_tSort ch).
Qed.

(** And so the single residue of the constructor-spine family is not a residue:
    BOTH inputs to [arity_reach_not_sort_of] come out of Property 1, with no
    reduction half and no relevance exclusivity. *)
Theorem arity_reach_not_sort_of_inj : @arity_reach_not_sort cf Σ.
Proof using wfΣ hinj.
  exact (arity_reach_not_sort_of ind_arity_upto_not_sort_of_inj
           ind_arity_upto_tProd_inv_of_inj).
Qed.

End ShapeOfInj.

(** The environment-quantified form, written as the LIFT. *)
Theorem arity_reach_not_sort_env_of_inj {cf : checker_flags}
  (hinj : @ChainTypeConstructorsInj_env cf) :
  forall Σ : global_env_ext, wf Σ -> @arity_reach_not_sort cf Σ.
Proof.
  intros Σ wfΣ.
  exact (@arity_reach_not_sort_of_inj cf Σ wfΣ (hinj Σ wfΣ)).
Qed.
