(* Distributed under the terms of the MIT license. *)
(** Typing of record eta expansions from constructor and projection
   telescopes. The file also tracks constructor-spine types through
   conversion chains, reducing exclusion of sort types to
   [arity_reach_not_sort]. Longer notes:
   [proof-commentary.md#pcuicrecordeta]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv
     PCUICSubslet PCUICSubstitution PCUICValidity PCUICValidityFull
     PCUICSortRelevance
     PCUICTypeShape PCUICConvCheckSound
     PCUICIndSpine.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section RecordEta.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(* [prod_telescope] records argument domains and the residual type. Products
   consume arguments; lets unfold without consuming one. Argument typings are
   supplied separately against the recorded domains. *)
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
Derive Signature for prod_telescope.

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

(** The parameter telescope consumes record parameters at their declared
   types. The projection telescope then types the fields used by the eta
   expansion; both are explicit section dependencies. *)
Definition ctor_param_telescope : Type :=
  forall Γ p mdecl idecl cdecl pdecl univ args w,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = mdecl.(ind_npars) ->
    Σ ;;; Γ |- w : mkApps (tInd p.(proj_ind) univ) args ->
    ∑ ptys, ∑ T,
      prod_telescope Γ (type_of_constructor mdecl cdecl (p.(proj_ind), 0) univ)
        args ptys T
      × All2 (fun a A => Σ ;;; Γ |- a : A) args ptys.

(** After parameters, constructor domains match the stored projection types.
   Quantifying the residual [T] lets callers reuse their parameter walk. *)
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

(** Recover each projection type's sort from the corresponding
   constructor-telescope domain using validity and product inversion. The
   walk supplies the sorting premise needed to build [type_Proj]. *)

Local Definition gv : validity_global Σ := validity_global_of (wfΣ := wfΣ).

(** Apply a function along a telescope, supplying each argument's typing once
   its domain is known to be sorted. Return the entry sorts as well, so
   projection validity can select the required field. *)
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
    + exact (@cumul_zeta cf typing Σ Γ Conv _ _ _ _ (tSort s) _ hj ht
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
    Conversion/PCUICConvCheckSound.v. *)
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

(* Inductive-spine inversion supplies the universe-instance consistency
   needed to type the record constructor. [PCUICIndSpine] derives it from
   validity. *)
Context (hIndSpine : PCUICConvCheckSound.ind_spine_inversion Σ).

(** The constructor-parameter and record-projection telescope hypotheses. *)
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
    Conversion/PCUICConvCheckSound.v, verbatim. *)
Theorem record_eta_typing_of : record_eta_typing Σ.
Proof using wfΣ hIndSpine hCtorParamTelescope hRecordProjTelescope.
  intros Γ p mdecl idecl cdecl pdecl univ args w hd hlen hw.
  destruct (record_eta_walk hd hlen hw) as (ptys & hty & _).
  exact hty.
Qed.

(** A projection's instantiated type is the corresponding entry of the
   record's projection telescope. The telescope walk sorts every entry,
   yielding projection validity from the two telescope hypotheses. *)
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

(** One [Conv] conversion step BETWEEN TYPES.  This file made that
    restriction locally first, on the observation that [ct_conv], the only rule
    of [ctor_spine_type] that converts, always carries a SORT index, its two
    sides being types.  [cstep] of Conversion/PCUICSortRelevance.v now carries
    the same index for the same reason, so the two coincide and the conversion
    below is the identity; the name is kept because the statements of this file
    read better with it. *)
Definition sort_cstep (Γ : context) (X Y : term) : Type :=
  ∑ s, @cumulSpec0 cf typing Σ Γ Conv X Y (tSort s).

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

(** Specialize [telescope_chain_app] to an inductive codomain. Its spine step
   preserves the inductive-telescope shape and supplies the chain required by
   [ind_arity_upto_tProd_inv]. *)
Theorem ind_arity_upto_tProd_inv_of_telescope (h : telescope_chain_app Σ) :
  @ind_arity_upto_tProd_inv cf Σ.
Proof using wfΣ.
  intros Γ na A B a s hprodty ha [Δ [ind [u [l ch]]]].
  destruct (h Γ Δ (mkApps (tInd ind u) l) na A B s a
              (inl (rigid_concl_ind ind u l)) ch hprodty ha) as [T1 [sp ch1]].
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
