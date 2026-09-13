(* Distributed under the terms of the MIT license. *)
(** * [chain_tProd_inj]: injectivity of [tProd] along a conversion chain

    [PCUICTelescopeChain.chain_tProd_inj] is one of the three facts that
    [telescope_chain_app] reduces to, and through it validity's residue
    [IndParamsStatement] (sections 128 to 130 of TO_REVIEW.md).  This file
    proves it, from the algorithmic layer.

    ** The route, and why it is available

    Every [cstep] carries a SORT index (section 126), so (O8) restricted to two
    TYPES compared at a sort, [SpecImpliesAlgoTypeStatement], applies to a chain
    step; the algorithmic relation is syntax directed, so its own injectivity of
    [tProd] is free, and Conversion/PCUICAlgoConvProps.v proves it under no
    hypothesis at all; and (O3) brings the result back to the specification.
    Until section 129 that route was circular, (O8) resting on
    [ValidityProjStatement] and so on [IndParamsStatement].

    ** What it costs

    Nothing new.  [gaps], [no_sort_at_sProp] and [relevance_exclusive] are in
    the root set; (O3) at the two layers is DISCHARGED, by
    [algo_impl_spec_check_of] and [algo_impl_spec_whnf_of] of
    Conversion/PCUICSoundnessOf.v, and is taken here by name only because this
    file sits beside that one rather than under it; and
    [SpecImpliesAlgoTypeStatement] is already assumed by
    Conversion/PCUICAlgoConvSubst.v and Conversion/PCUICAlgoConvSym.v.  So the
    first of the three facts [telescope_chain_app] reduces to is closed, and
    the account of validity's residue is now: (O8) at a sort index, plus
    [chain_rigid_not_tProd] and [letin_sort_inv].  Section 133 of
    TO_REVIEW.md.

    ** The invariant, and why it is "reduces to a product" and not "is one"

    The obvious induction carries "the current term IS a [tProd]" along the
    chain.  It does not work: one step relates [X] to [Y], and what the
    inversion gives is that Y's weak head NORMAL FORM is a product, while the
    next step starts at [Y].  Moving the chain from [Y] to its normal form
    would need a step prepended, and the chain would grow rather than shrink.

    So the invariant is that the current term WEAK HEAD REDUCES to a product,
    which is exactly what the inversion produces and what the next step's
    inversion consumes: [cc_red], the only rule of the checking layer, reduces
    both sides to weak head normal form itself, and [whnf_unique] identifies
    the normal form it chose with the one the invariant carries.  The chain is
    then traversed as it stands.

    ** The two conclusions are CHAINS

    Each step relates its domains at a sort of its own and [cumul_Trans]
    composes only at a fixed index, so what accumulates is a [Chain] and not a
    conversion.  The domains are related at [Conv], so the domain chain can be
    accumulated in EITHER direction; it is built in the direction the consumer
    wants, from the outer product's domain to the telescope's, since what that
    consumer does is retype the argument.  The codomains live in the context
    extended by the CURRENT domain, so composing them moves one context
    conversion per step, which is what the domain relation at that step is
    for. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
     PCUICEquality PCUICValidity PCUICValidityFull PCUICCumulTyping
     PCUICContextConversionTyp PCUICTelescopeChain PCUICSubstCongr.
From MetaRocq.PCUIC Require Import PCUICSortRelevance PCUICNormal PCUICAlgoConv
     PCUICAlgoConvProps PCUICOpenStatements PCUICIndSpine PCUICValidityProj
     PCUICInduction PCUICSubslet PCUICSubstitution PCUICLiftSubst
     PCUICUnivSubstitutionTyp PCUICUnivInstanceCongr PCUICClosedTyp
     PCUICWeakeningEnvTyp PCUICWeakeningEnv PCUICUnivSubstitutionConv
     PCUICContextSubst
     PCUICCasePredicate
     PCUICConstructSpine.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Section ChainProdInj.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The specification side. *)
Context (gaps : cumul_typing_gaps Σ).

(** (O8) restricted to two TYPES compared at a sort, which is what a [cstep]
    is.  The unrestricted (O8) is not needed. *)
Context (hO8Ty : @SpecImpliesAlgoTypeStatement cf Σ).

(** (O3) at the checking layer, PROVED as
    [Conversion/PCUICSoundnessOf.algo_impl_spec_check_of]; taken by name here
    because that file is downstream of the (O2) gaps and this one needs only
    the statement. *)
Context (hO3 : @AlgoImpliesSpecCheckStatement cf Σ).

(** (O3) at the whnf layer, the other projection of the same induction.  It is
    used once, to type the product the inversion produces: [red_typed] carries
    the typing of each step's SOURCE, so the typing of the normal form has to
    come from the comparison rather than from the reduction. *)
Context (hO3D : @AlgoImpliesSpecWhnfStatement cf Σ).

(** A sort is not at [sProp]: this kills [cd_PI], the one escape the inversion
    at a sort index leaves. *)
Context (hSort : @no_sort_at_sProp cf Σ).

(** [whnf_unique] asks for it. *)
Context (hRelExcl : relevance_exclusive Σ).

(** The binder judgement of a well typed product, in SUBJECT position: the same
    two-case induction as [PCUICValidity.inversion_Prod_dom] and
    [inversion_LetIn_decl], reading off what [wf_local] asks for. *)
Lemma inversion_Prod_decl {Γ} {na : aname} {A B T} :
  Σ ;;; Γ |- tProd na A B : T -> lift_typing typing Σ Γ (j_vass na A).
Proof using All.
  intros H. depind H.
  - clear X IHtyping. exact (lift_sorting_forget_univ l).
  - eauto.
Qed.

(** A term together with a weak head normal form of it that is a product. *)
Definition reduces_to_prod (Γ : context) (t : term)
  (na : aname) (A B : term) : Type :=
  whred (Σ := Σ) Γ t (tProd na A B).

Lemma reduces_to_prod_refl {Γ na A B} : reduces_to_prod Γ (tProd na A B) na A B.
Proof using Type. apply whred_refl. Qed.

(** Chains compose, and travel along a context conversion. *)
Lemma chain_app {Γ X Y Z} : Chain Σ Γ X Y -> Chain Σ Γ Y Z -> Chain Σ Γ X Z.
Proof using Type.
  induction 1 as [X|X X' Y st ch ih]; intro h; [exact h|].
  exact (chain_cons st (ih h)).
Qed.

Lemma chain_ctx {Γ Γ' X Y} :
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' -> Chain Σ Γ X Y -> Chain Σ Γ' X Y.
Proof using wfΣ.
  intros h w ch. induction ch as [X|X X' Y [s1 st] ch ih].
  - apply chain_nil.
  - eapply chain_cons; [|exact ih]. exists s1.
    exact (context_cumulativity_cumulSpec0 h w st).
Qed.

(** ONE step of the chain.  This is where the algorithmic layer is used, and
    the only place: [hO8Ty] turns the step into a checking comparison, whose
    single rule [cc_red] has already reduced both sides to weak head normal
    form; [whnf_unique] says the left one it chose is the product the invariant
    carries, and [conv_whnf_tProd_inv] reads the right one off.  [cd_PI] is the
    one escape and [hSort] closes it. *)
Lemma step_prod {Γ X Y} {na0 : aname} {A0 D0 s1} :
  wf_local Σ Γ ->
  wf_local Σ (Γ ,, vass na0 A0) ->
  reduces_to_prod Γ X na0 A0 D0 ->
  @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s1) ->
  ∑ (na1 : aname) A1 D1,
    reduces_to_prod Γ Y na1 A1 D1
    × Chain Σ Γ A1 A0
    × Chain Σ (Γ ,, vass na0 A0) D0 D1
    × wf_local Σ (Γ ,, vass na1 A1)
    × cumul_ctx Σ (Γ ,, vass na0 A0) (Γ ,, vass na1 A1).
Proof using All.
  intros wfG wfext hred hst.
  pose proof (halgo := hO8Ty Γ Cumul X Y s1 wfG hst). depelim halgo.
  apply red_typed_tSort in r as ->.
  assert (et' : t' = tProd na0 A0 D0).
  { eapply whnf_unique;
      [exact (red_typed_whred r0)|exact w0|exact hred|apply whnf_tProd]. }
  subst t'.
  destruct (conv_whnf_tProd_inv c)
    as [[e|(na1 & A1 & D1 & t1 & t2 & e & eann & hdom & hcod & hcmp)]|hirr].
  - (* the step does not move the product *)
    subst u'. exists na0, A0, D0. repeat split.
    + exact (red_typed_whred r1).
    + apply chain_nil.
    + apply chain_nil.
    + exact wfext.
    + exact (cumul_ctx_pb_refl wfext).
  - (* the step moves it, and (O3) brings the two comparisons back to the
       specification, where they are single chain steps *)
    subst u'. exists na1, A1, D1.
    pose proof (hdomS := hO3 Γ Conv A0 A1 (tSort t1) hdom).
    pose proof (hcodS := hO3 (Γ ,, vass na0 A0) Cumul D0 D1 (tSort t2) hcod).
    destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A0 A1 (tSort t1) hdomS)
      as [hA0t hA1t].
    (* [red_typed] carries the typing of each step's SOURCE, so the normal
       form is typed from the COMPARISON, not from the reduction *)
    pose proof (hprodS := hO3D Γ Cumul (tProd na0 A0 D0) (tProd na1 A1 D1)
                            (tSort s1) c).
    destruct (cumulSpec0_typing Σ wfΣ gaps Γ Cumul _ _ (tSort s1) hprodS)
      as [_ hP1].
    assert (wf1 : wf_local Σ (Γ ,, vass na1 A1))
      by (constructor; [exact wfG|exact (inversion_Prod_decl hP1)]).
    repeat split.
    + exact (red_typed_whred r1).
    + eapply chain_cons; [|apply chain_nil]. exists t1.
      exact (cumul_Sym typing Σ Γ Cumul A0 A1 (tSort t1) hdomS).
    + eapply chain_cons; [|apply chain_nil]. exists t2. exact hcodS.
    + exact wf1.
    + constructor; [exact (cumul_ctx_pb_refl wfG)|].
      eapply all_decls_alpha_vass; [exact eann|].
      split; [|exact hA1t].
      exact (cumul_Sym typing Σ Γ Cumul A1 A0 (tSort t1)
               (cumul_Sym typing Σ Γ Conv A0 A1 (tSort t1) hdomS)).
  - (* [cd_PI], at a sort index *)
    exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(** The chain, traversed as it stands. *)
Lemma chain_prod_gen {Γ X Z} (ch : Chain Σ Γ X Z) :
  forall (na0 : aname) A0 D0,
  wf_local Σ Γ -> wf_local Σ (Γ ,, vass na0 A0) ->
  reduces_to_prod Γ X na0 A0 D0 ->
  ∑ (na1 : aname) A1 D1,
    reduces_to_prod Γ Z na1 A1 D1
    × Chain Σ Γ A1 A0
    × Chain Σ (Γ ,, vass na0 A0) D0 D1.
Proof using All.
  induction ch as [X|X Y Z [s1 stc] ch ih];
    intros na0 A0 D0 wfG wfext hred.
  - exists na0, A0, D0. split; [exact hred|]. split; apply chain_nil.
  - destruct (step_prod wfG wfext hred stc)
      as (na1 & A1 & D1 & hredY & chA & chD & wf1 & hcc).
    destruct (ih na1 A1 D1 wfG wf1 hredY)
      as (na2 & A2 & D2 & hredZ & chA' & chD').
    exists na2, A2, D2. split; [exact hredZ|]. split.
    + exact (chain_app chA' chA).
    + exact (chain_app chD (chain_ctx hcc wfext chD')).
Qed.

(* ========================================================================== *)
(** * The second fact: no rigid codomain chain-converts to a product          *)
(*                                                                            *)
(*  The same argument as [chain_tProd_inj], read at the other two heads, and   *)
(*  simpler: no relations are accumulated, only the SHAPE is propagated, so    *)
(*  (O3) is not used at all.                                                   *)
(*                                                                            *)
(*  One ingredient had to be generalised first, and it is why this looked      *)
(*  harder than it is: [conv_whnf_tSort_inv] of                                *)
(*  Conversion/PCUICAlgoConvProps.v pins a sort on BOTH sides, so it           *)
(*  PRESUPPOSES what the propagation needs.  Its right-hand side is left open  *)
(*  below, by the same [depelim], and then a sort behaves exactly as a product *)
(*  does.  The applied-inductive case needed nothing:                          *)
(*  [conv_whnf_mkApps_tInd_inv] already quantifies its right-hand side.        *)
(* ========================================================================== *)

(** [conv_whnf_tSort_inv] of Conversion/PCUICAlgoConvProps.v pins a sort on
    BOTH sides, so it presupposes what the propagation below needs.  This is
    the same case analysis with the right-hand side left open. *)
Lemma conv_whnf_tSort_right {Γ pb s u S} :
  Σ ;;; Γ ⊢ tSort s ≤D[pb] u : tSort S ->
  (∑ s', u = tSort s') + is_irrelevant typing Σ Γ (tSort S).
Proof using Type.
  intro h. depelim h.
  - exfalso. eapply whne_tSort_False; eassumption.
  - exfalso. eapply conv_ne_whnf_tSort; eassumption.
  - exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  - now right.
  - exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  - left. now eexists.
  - exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  - exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
Qed.

(** A rigid codomain is weak head normal. *)
Lemma rigid_whnf {Γ R} : rigid_concl R -> whnf Σ Γ R.
Proof using Type.
  intros [[ps ->]|[ind [u [l ->]]]]; [apply whnf_tSort|apply whnf_tInd].
Qed.

(** One step: a rigid weak head normal form stays rigid.  The same argument as
    [step_prod], at the other two heads. *)
Lemma step_rigid {Γ X Y R s1} :
  wf_local Σ Γ ->
  whred (Σ := Σ) Γ X R -> rigid_concl R ->
  @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s1) ->
  ∑ R', whred (Σ := Σ) Γ Y R' × rigid_concl R'.
Proof using wfΣ gaps hO8Ty hSort hRelExcl.
  intros wfG hred hrig hst.
  pose proof (halgo := hO8Ty Γ Cumul X Y s1 wfG hst). depelim halgo.
  apply red_typed_tSort in r as ->.
  assert (et' : t' = R).
  { eapply whnf_unique;
      [exact (red_typed_whred r0)|exact w0|exact hred|exact (rigid_whnf hrig)]. }
  subst t'.
  destruct hrig as [[ps ->]|[ind [u0 [l ->]]]].
  - destruct (conv_whnf_tSort_right c) as [[s' ->]|hirr].
    + exists (tSort s'). split;
        [exact (red_typed_whred r1)|exact (rigid_concl_sort s')].
    + exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  - destruct (conv_whnf_mkApps_tInd_inv c)
      as [[e|(univ' & args' & mdecl & idecl & sp & e & _)]|hirr].
    + subst u'. exists (mkApps (tInd ind u0) l). split;
        [exact (red_typed_whred r1)|exact (rigid_concl_ind _ _ _)].
    + subst u'. exists (mkApps (tInd ind univ') args'). split;
        [exact (red_typed_whred r1)|exact (rigid_concl_ind _ _ _)].
    + exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

Lemma chain_rigid_gen {Γ X Z} (ch : Chain Σ Γ X Z) :
  wf_local Σ Γ ->
  forall R, whred (Σ := Σ) Γ X R -> rigid_concl R ->
  ∑ R', whred (Σ := Σ) Γ Z R' × rigid_concl R'.
Proof using wfΣ gaps hO8Ty hSort hRelExcl.
  induction ch as [X|X Y Z [s1 stc] ch ih]; intros wfG R hred hrig.
  - exists R. split; [exact hred|exact hrig].
  - destruct (step_rigid wfG hred hrig stc) as (R1 & hred1 & hrig1).
    exact (ih wfG R1 hred1 hrig1).
Qed.

(** [chain_rigid_not_tProd] of PCUICTelescopeChain.v. *)
Theorem chain_rigid_not_tProd_of : @chain_rigid_not_tProd cf Σ.
Proof using wfΣ gaps hO8Ty hSort hRelExcl.
  intros Γ C na A B rc ch.
  depelim ch.
  - (* the empty chain: the rigid codomain IS the product *)
    exact (rigid_concl_not_tProd rc na A B eq_refl).
  - (* [wf_local] is not a premise of the statement and does not have to be:
       the first step types its left side at a sort. *)
    destruct c as [s1 stc].
    pose proof (hX := fst (cumulSpec0_typing Σ wfΣ gaps Γ Cumul C Y (tSort s1) stc)).
    pose proof (wfG := typing_wf_local hX).
    destruct (step_rigid wfG (whred_refl Γ C) rc stc) as (R1 & hred1 & hrig1).
    destruct (chain_rigid_gen ch wfG R1 hred1 hrig1) as (R' & hredZ & hrigZ).
    assert (e : R' = tProd na A B).
    { eapply whnf_unique;
        [exact hredZ|exact (rigid_whnf hrigZ)|apply whred_refl|apply whnf_tProd]. }
    subst R'.
    exact (rigid_concl_not_tProd hrigZ na A B eq_refl).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(** [chain_tProd_inj] of PCUICTelescopeChain.v. *)
Theorem chain_tProd_inj_of : @chain_tProd_inj cf Σ.
Proof using All.
  intros Γ na0 A0 D0 na A B s0 s hX hZ ch.
  pose proof (wfG := typing_wf_local hX).
  destruct (inversion_Prod_codom hX) as [sD hD0].
  pose proof (wfext := typing_wf_local hD0).
  destruct (chain_prod_gen ch na0 A0 D0 wfG wfext reduces_to_prod_refl)
    as (na1 & A1 & D1 & hredZ & chA & chD).
  (* the right end is already a weak head normal form, so the normal form the
     induction arrived at is it *)
  assert (e : tProd na1 A1 D1 = tProd na A B).
  { eapply whnf_unique;
      [exact hredZ|apply whnf_tProd|apply whred_refl|apply whnf_tProd]. }
  noconf e.
  split; [exact chA|exact chD].
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(* ========================================================================== *)
(** * The same at an applied inductive                                        *)
(*                                                                            *)
(*  [conv_whnf_mkApps_tInd_inv] already quantifies its right-hand side, so     *)
(*  this needs less work than the sort case did.  What accumulates along the   *)
(*  chain is the HEAD and the LENGTH of the spine, which is exactly what       *)
(*  [PCUICConstructSpine.ind_telescope_chain_ind] asks for; the universe       *)
(*  instances are deliberately not asked for there, [cumul_Ind] comparing them *)
(*  positionwise rather than fixing them, and the spines relate at the         *)
(*  inductive's type AT THAT STEP's instance, so they do not compose without   *)
(*  moving the type.                                                          *)
(* ========================================================================== *)

(* ========================================================================== *)
(** * The ENTRIES of two related spines                                       *)
(*                                                                            *)
(*  What a step gives is a [conv_spine], whose entries are compared at the     *)
(*  successive domains of the inductive's type AT THAT STEP's instance.  Two   *)
(*  consecutive steps therefore compare their entries at DIFFERENT types, and  *)
(*  [cumul_Trans] composes only at a fixed index.  The answer is the one       *)
(*  [Chain] gives for types: a chain, here at arbitrary indices, since the     *)
(*  entries are TERMS and their types are not sorts.                          *)
(* ========================================================================== *)

Inductive TChain (Γ : context) : term -> term -> Type :=
| tchain_nil t : TChain Γ t t
| tchain_cons t v u :
    (∑ A, @cumulSpec0 cf typing Σ Γ Conv t v A) -> TChain Γ v u -> TChain Γ t u.

Lemma tchain_app {Γ t v w} : TChain Γ t v -> TChain Γ v w -> TChain Γ t w.
Proof using Type.
  intro h1. induction h1 as [t|t v0 u0 st ch ih]; intro h2; [exact h2|].
  exact (tchain_cons Γ t v0 _ st (ih h2)).
Qed.

(** The entries of a [conv_spine], forgetting at which domain each was
    compared. *)
Lemma conv_spine_All2 {R S Γ T args args' T'} :
  conv_spine R S Γ T args args' T' ->
  All2 (fun a a' => ∑ A, R Γ a a' A) args args'.
Proof using Type.
  induction 1; constructor; [now eexists|assumption].
Qed.

Lemma conv_spine_length {R S Γ T args args' T'} :
  conv_spine R S Γ T args args' T' -> #|args| = #|args'|.
Proof using Type.
  induction 1; cbn; [reflexivity|now f_equal].
Qed.

Lemma step_ind {Γ X Y i univ args s1} :
  wf_local Σ Γ ->
  whred (Σ := Σ) Γ X (mkApps (tInd i univ) args) ->
  @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s1) ->
  ∑ univ' args',
    whred (Σ := Σ) Γ Y (mkApps (tInd i univ') args')
    × cmp_universe_instance (compare_universe Σ Conv) univ univ'
    × All2 (TChain Γ) args args'.
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros wfG hred hst.
  pose proof (halgo := hO8Ty Γ Cumul X Y s1 wfG hst). depelim halgo.
  apply red_typed_tSort in r as ->.
  assert (et' : t' = mkApps (tInd i univ) args).
  { eapply whnf_unique;
      [exact (red_typed_whred r0)|exact w0|exact hred|apply whnf_tInd]. }
  subst t'.
  destruct (conv_whnf_mkApps_tInd_inv c)
    as [[e|(univ' & args' & mdecl & idecl & sp & e & hdecl & hcu & hcu' & hui & hsp)]|hirr].
  - subst u'. exists univ, args. split; [exact (red_typed_whred r1)|].
    split; [reflexivity|].
    apply All2_refl. intro. apply tchain_nil.
  - subst u'. exists univ', args'. split; [exact (red_typed_whred r1)|].
    split; [exact hui|].
    (* the entries, brought back to the specification one at a time *)
    eapply All2_impl; [exact (conv_spine_All2 hsp)|].
    intros a a' [A ha]. eapply tchain_cons; [|apply tchain_nil].
    exists A. exact (hO3 Γ Conv a a' A ha).
  - exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

Lemma chain_ind_gen {Γ X Z} (ch : Chain Σ Γ X Z) :
  wf_local Σ Γ ->
  forall i univ args, whred (Σ := Σ) Γ X (mkApps (tInd i univ) args) ->
  ∑ univ' args',
    whred (Σ := Σ) Γ Z (mkApps (tInd i univ') args')
    × cmp_universe_instance (compare_universe Σ Conv) univ univ'
    × All2 (TChain Γ) args args'.
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  induction ch as [X|X Y Z [s1 stc] ch ih]; intros wfG i univ args hred.
  - exists univ, args. split; [exact hred|]. split; [reflexivity|].
    apply All2_refl. intro. apply tchain_nil.
  - destruct (step_ind wfG hred stc) as (univ1 & args1 & hred1 & hui1 & hent1).
    destruct (ih wfG i univ1 args1 hred1)
      as (univ2 & args2 & hredZ & hui2 & hent2).
    exists univ2, args2. split; [exact hredZ|]. split.
    + etransitivity; [exact hui1|exact hui2].
    + eapply All2_trans; [|exact hent1|exact hent2].
      intros x y z. apply tchain_app.
Qed.

(** Injectivity of an applied inductive along a chain: the HEAD, the universe
    instances, and the entries pointwise.  The length follows by
    [All2_length]. *)
Theorem chain_tInd_inj_of {Γ i univ args i' univ' args'} :
  Chain Σ Γ (mkApps (tInd i univ) args) (mkApps (tInd i' univ') args') ->
  (i = i')
  × cmp_universe_instance (compare_universe Σ Conv) univ univ'
  × All2 (TChain Γ) args args'.
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros ch. depelim ch.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
    noconf hhd. split; [reflexivity|]. split; [reflexivity|].
    subst args'. apply All2_refl. intro. apply tchain_nil.
  - destruct c as [s1 stc].
    pose proof (hX := fst (cumulSpec0_typing Σ wfΣ gaps Γ Cumul _ Y (tSort s1) stc)).
    pose proof (wfG := typing_wf_local hX).
    destruct (chain_ind_gen (chain_cons (s1; stc) ch) wfG i univ args
                (whred_refl Γ _)) as (univ2 & args2 & hredZ & hui & hent).
    assert (e : mkApps (tInd i univ2) args2 = mkApps (tInd i' univ') args').
    { eapply whnf_unique;
        [exact hredZ|apply whnf_tInd|apply whred_refl|apply whnf_tInd]. }
    destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
    noconf hhd. subst args2.
    split; [reflexivity|]. split; [exact hui|exact hent].
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(** The shape half of [step_prod], without the relations and so without the
    [wf_local] of the extension. *)
Lemma step_prod_shape {Γ X Y} {na0 : aname} {A0 D0 s1} :
  wf_local Σ Γ ->
  whred (Σ := Σ) Γ X (tProd na0 A0 D0) ->
  @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s1) ->
  ∑ (na1 : aname) A1 D1, whred (Σ := Σ) Γ Y (tProd na1 A1 D1).
Proof using wfΣ hO8Ty hSort hRelExcl.
  intros wfG hred hst.
  pose proof (halgo := hO8Ty Γ Cumul X Y s1 wfG hst). depelim halgo.
  apply red_typed_tSort in r as ->.
  assert (et' : t' = tProd na0 A0 D0).
  { eapply whnf_unique;
      [exact (red_typed_whred r0)|exact w0|exact hred|apply whnf_tProd]. }
  subst t'.
  destruct (conv_whnf_tProd_inv c)
    as [[e|(na1 & A1 & D1 & t1 & t2 & e & _)]|hirr].
  - subst u'. exists na0, A0, D0. exact (red_typed_whred r1).
  - subst u'. exists na1, A1, D1. exact (red_typed_whred r1).
  - exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

Lemma chain_prod_shape {Γ X Z} (ch : Chain Σ Γ X Z) :
  wf_local Σ Γ ->
  forall (na0 : aname) A0 D0, whred (Σ := Σ) Γ X (tProd na0 A0 D0) ->
  ∑ (na1 : aname) A1 D1, whred (Σ := Σ) Γ Z (tProd na1 A1 D1).
Proof using wfΣ hO8Ty hSort hRelExcl.
  induction ch as [X|X Y Z [s1 stc] ch ih]; intros wfG na0 A0 D0 hred.
  - exists na0, A0, D0. exact hred.
  - destruct (step_prod_shape wfG hred stc) as (na1 & A1 & D1 & hred1).
    exact (ih wfG na1 A1 D1 hred1).
Qed.

(* ========================================================================== *)
(** * The telescope, weak head reduced                                        *)
(*                                                                            *)
(*  [it_mkProd_or_LetIn Δ C] zeta-reduces its OUTER lets, and then either hits *)
(*  an assumption, and is a [tProd], or runs out of binders, and is [C] with   *)
(*  those lets substituted.  Which of the two is decided by                    *)
(*  [context_assumptions Δ], which [subst_context] preserves, so the two cases *)
(*  are two inductions on the length of Δ and not one case analysis.           *)
(* ========================================================================== *)

Lemma telescope_ind_whred_nil {Γ} Δ {ind u l} :
  context_assumptions Δ = 0 ->
  ∑ l', whred (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
          (mkApps (tInd ind u) l') × (#|l'| = #|l|).
Proof using Type.
  induction Δ using PCUICInduction.ctx_length_rev_ind in l |- *; intro hass.
  - exists l. split; [apply whred_refl|reflexivity].
  - rename Γ0 into Δ0. rename X into IH.
    rewrite it_mkProd_or_LetIn_app /= /mkProd_or_LetIn /=.
    destruct d as [na [b|] ty]; cbn in hass.
    + (* a definition: zeta, and the telescope under it is one shorter *)
      cbn. rewrite context_assumptions_app /= Nat.add_0_r in hass.
      destruct (IH (subst_context [b] 0 Δ0)
                  ltac:(now rewrite subst_context_length)
                  (map (subst [b] #|Δ0|) l)
                  ltac:(now rewrite context_assumptions_subst_context))
        as [l' [hred elen]].
      exists l'. split; [|now rewrite elen length_map].
      eapply whred_step; [apply wh_zeta|].
      rewrite /subst1 subst_it_mkProd_or_LetIn subst_mkApps /= Nat.add_0_r.
      exact hred.
    + (* an assumption: [context_assumptions] is not 0 *)
      exfalso. rewrite context_assumptions_app /= in hass. lia.
Qed.

Lemma telescope_ind_whred_prod {Γ} Δ {C} :
  context_assumptions Δ <> 0 ->
  ∑ (na : aname) A B,
    whred (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) (tProd na A B).
Proof using Type.
  induction Δ using PCUICInduction.ctx_length_rev_ind in C |- *; intro hass.
  - cbn in hass. lia.
  - rename Γ0 into Δ0. rename X into IH.
    rewrite it_mkProd_or_LetIn_app /= /mkProd_or_LetIn /=.
    destruct d as [na [b|] ty]; cbn in hass.
    + (* a definition: zeta, and the assumptions are unchanged *)
      cbn. rewrite context_assumptions_app /= Nat.add_0_r in hass.
      destruct (IH (subst_context [b] 0 Δ0)
                  ltac:(now rewrite subst_context_length)
                  (subst [b] #|Δ0| C)
                  ltac:(now rewrite context_assumptions_subst_context))
        as (na1 & A1 & B1 & hred).
      exists na1, A1, B1.
      eapply whred_step; [apply wh_zeta|].
      rewrite /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r. exact hred.
    + (* an assumption: the telescope IS a product *)
      cbn. exists na, ty, (it_mkProd_or_LetIn Δ0 C). apply whred_refl.
Qed.

(** [PCUICConstructSpine.ind_telescope_chain_ind], the inductive analogue of
    [telescope_chain_app] and what (G2a) waits on.  Its three conclusions are
    the two whnf computations above and the two propagations: a telescope with
    an assumption left reduces to a PRODUCT, which no chain can carry to an
    applied inductive, so the assumptions are exhausted; and with none left it
    reduces to the codomain, whose head and spine length the chain preserves. *)
Theorem ind_telescope_chain_ind_of : @ind_telescope_chain_ind cf Σ.
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros Γ Δ ind u l ind' u' l' ch.
  assert (hass : context_assumptions Δ = 0).
  { destruct (Nat.eq_dec (context_assumptions Δ) 0) as [e|ne]; [exact e|].
    exfalso.
    destruct (telescope_ind_whred_prod (Γ := Γ) Δ
                (C := mkApps (tInd ind u) l) ne) as (na0 & A0 & D0 & hredP).
    assert (hP : ∑ (na1 : aname) A1 D1,
                   whred (Σ := Σ) Γ (mkApps (tInd ind' u') l') (tProd na1 A1 D1)).
    { depelim ch.
      - rewrite H. exists na0, A0, D0. exact hredP.
      - destruct c as [s1 stc].
        pose proof (hX := fst (cumulSpec0_typing Σ wfΣ gaps Γ Cumul _ Y
                                 (tSort s1) stc)).
        exact (chain_prod_shape (chain_cons (s1; stc) ch) (typing_wf_local hX)
                 na0 A0 D0 hredP). }
    destruct hP as (na1 & A1 & D1 & hredP').
    assert (e : tProd na1 A1 D1 = mkApps (tInd ind' u') l').
    { eapply whnf_unique;
        [exact hredP'|apply whnf_tProd|apply whred_refl|apply whnf_tInd]. }
    symmetry in e. now apply mkApps_tProd_inv in e as [_ [=]]. }
  destruct (telescope_ind_whred_nil (Γ := Γ) Δ (ind := ind) (u := u) (l := l) hass)
    as [l0 [hred0 elen0]].
  assert (hI : ∑ univ2 args2,
                 whred (Σ := Σ) Γ (mkApps (tInd ind' u') l')
                   (mkApps (tInd ind univ2) args2) × #|l0| = #|args2|).
  { depelim ch.
    - rewrite H. exists u, l0. split; [exact hred0|reflexivity].
    - destruct c as [s1 stc].
      pose proof (hX := fst (cumulSpec0_typing Σ wfΣ gaps Γ Cumul _ Y
                               (tSort s1) stc)).
      destruct (chain_ind_gen (chain_cons (s1; stc) ch) (typing_wf_local hX)
                  ind u l0 hred0) as (univ2 & args2 & hredZ & _ & hent).
      exists univ2, args2. split; [exact hredZ|exact (All2_length hent)]. }
  destruct hI as (univ2 & args2 & hredI & elen).
  assert (e : mkApps (tInd ind univ2) args2 = mkApps (tInd ind' u') l').
  { eapply whnf_unique;
      [exact hredI|apply whnf_tInd|apply whred_refl|apply whnf_tInd]. }
  destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
  noconf hhd.
  split; [exact hass|]. split; [reflexivity|].
  now rewrite -elen0 elen htl.
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(** The same at the telescope, with the ENTRIES.  The spine the chain relates
    to [l'] is not [l] but [l] with the telescope's lets substituted into it,
    which is what the zeta reduction produces and what a consumer that has
    replayed the telescope has in hand; [l0] is exposed for that reason. *)
Theorem ind_telescope_chain_ind_entries :
  forall (Γ Δ : context) (ind : inductive) (u : Instance.t) (l : list term)
         (ind' : inductive) (u' : Instance.t) (l' : list term),
    Chain Σ Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
              (mkApps (tInd ind' u') l') ->
    (context_assumptions Δ = 0) × (ind = ind')
    × ∑ l0,
        whred (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
          (mkApps (tInd ind u) l0)
        × (#|l0| = #|l|)
        × cmp_universe_instance (compare_universe Σ Conv) u u'
        × All2 (TChain Γ) l0 l'.
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros Γ Δ ind u l ind' u' l' ch.
  destruct (ind_telescope_chain_ind_of Γ Δ ind u l ind' u' l' ch)
    as (hass & eind & _).
  destruct (telescope_ind_whred_nil (Γ := Γ) Δ (ind := ind) (u := u) (l := l) hass)
    as [l0 [hred0 elen0]].
  split; [exact hass|]. split; [exact eind|].
  exists l0. split; [exact hred0|]. split; [exact elen0|].
  depelim ch.
  - (* the empty chain: the telescope IS the applied inductive *)
    rewrite <- H in hred0.
    assert (e : mkApps (tInd ind u) l0 = mkApps (tInd ind' u') l').
    { eapply whnf_unique;
        [exact hred0|apply whnf_tInd|apply whred_refl|apply whnf_tInd]. }
    destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
    noconf hhd. subst l'.
    split; [reflexivity|]. apply All2_refl. intro. apply tchain_nil.
  - destruct c as [s1 stc].
    pose proof (hX := fst (cumulSpec0_typing Σ wfΣ gaps Γ Cumul _ Y (tSort s1) stc)).
    destruct (chain_ind_gen (chain_cons (s1; stc) ch) (typing_wf_local hX)
                ind u l0 hred0) as (univ2 & args2 & hredZ & hui & hent).
    assert (e : mkApps (tInd ind univ2) args2 = mkApps (tInd ind' u') l').
    { eapply whnf_unique;
        [exact hredZ|apply whnf_tInd|apply whred_refl|apply whnf_tInd]. }
    destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
    noconf hhd. subst args2.
    split; [exact hui|exact hent].
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(* ========================================================================== *)
(** * What is left                                                            *)
(*                                                                            *)
(*  Two of the three facts PCUICTelescopeChain.v reduces [telescope_chain_app] *)
(*  to are proved above, so the whole of validity's residue now sits behind    *)
(*  [letin_sort_inv] and the hypotheses of this section.  The two theorems     *)
(*  below say exactly that, so that the remaining debt is visible in one type. *)
(* ========================================================================== *)

Theorem telescope_chain_app_of_letin (hLet : @letin_sort_inv cf Σ) :
  telescope_chain_app Σ.
Proof using All.
  exact (telescope_chain_app_of gaps chain_rigid_not_tProd_of
           chain_tProd_inj_of hLet).
Qed.

(** [PCUICValidityProj.IndParamsStatement], validity's residue, from
    [letin_sort_inv] and this section's hypotheses.  Through
    [PCUICValidityFull.validity_proj_of_ind_params] this is also (G5), through
    Conversion/PCUICAlgoConvSym.v it is [cd_eta_record]'s parameter subslet,
    and through PCUICConstructSpine.v it is (G2a). *)
Theorem ind_params_of_letin (hLet : @letin_sort_inv cf Σ) :
  @IndParamsStatement cf Σ.
Proof using All.
  exact (ind_params_of_conversion_facts gaps chain_rigid_not_tProd_of
           chain_tProd_inj_of hLet).
Qed.

(* ========================================================================== *)
(** * From a [conv_spine] to a [conv_subslet]                                 *)
(*                                                                            *)
(*  One step of a chain hands back a [conv_spine] over the inductive's         *)
(*  declared type, and a [conv_spine]'s entries are compared at exactly the    *)
(*  types a [conv_subslet] prescribes: the successive domains of the           *)
(*  telescope, under the entries already consumed.  So the two are the same    *)
(*  data, and this section converts one into the other.                        *)
(*                                                                            *)
(*  There is ONE thing to repair.  A [conv_spine] types its PRIMED entries at  *)
(*  the UNPRIMED types: its recursion substitutes the LEFT entry, so the       *)
(*  primed side never gets a type of its own, while [conv_subslet] asks for    *)
(*  [a' : subst0 s' T].  Each primed entry is therefore retyped by             *)
(*  [type_Cumul] along [typing_subst_congr_list] on the declaration's type,    *)
(*  with the [conv_subslet] built so far as the induction's invariant.  That   *)
(*  is the same move [conv_subst_Up'] makes under a binder, and it is why the  *)
(*  accumulator is carried rather than the telescope being peeled from the     *)
(*  inside.                                                                    *)
(*                                                                            *)
(*  [conv_spine] has no let-in step, so a telescope with a let can only be     *)
(*  walked by the EMPTY spine.  That case is not degenerate here: the lets     *)
(*  still have to be added to the [conv_subslet], and their entries are        *)
(*  related by the congruence on the let's BODY.                               *)
(* ========================================================================== *)

(** Splitting a substitution of a context, the context analogue of
    [subst_app_simpl].  Upstream it is [PCUICSpine.subst_app_context_gen],
    and that file is not on this branch. *)
Lemma subst_app_context_gen s s' k Ξ :
  subst_context (s ++ s') k Ξ = subst_context s k (subst_context s' (k + #|s|) Ξ).
Proof using Type.
  induction Ξ as [|d Ξ ih] in k |- *; [reflexivity|].
  rewrite !subst_context_snoc ih /=.
  f_equal. rewrite /subst_decl /map_decl /=. len.
  f_equal.
  - destruct (decl_body d) => //=. f_equal.
    rewrite subst_app_simpl. lia_f_equal.
  - rewrite subst_app_simpl. lia_f_equal.
Qed.

Lemma assumption_context_snoc_ass {Ξ : context} {na : aname} {T} :
  assumption_context (Ξ ++ [vass na T]) -> assumption_context Ξ.
Proof using Type.
  induction Ξ as [|d Ξ ih]; cbn; intro h; [constructor|].
  depelim h. constructor. now apply ih.
Qed.

Lemma assumption_context_snoc_def {Ξ : context} {na : aname} {b T} :
  assumption_context (Ξ ++ [vdef na b T]) -> False.
Proof using Type.
  induction Ξ as [|d Ξ ih]; cbn; intro h; [depelim h|].
  depelim h. now apply ih.
Qed.

Lemma conv_spine_conv_subslet_gen {Γ} (Ξ : context) :
  wf_local Σ Γ ->
  forall Δ0 s2 s2', conv_subslet (Σ := Σ) Γ s2 s2' Δ0 ->
  wf_local Σ (Γ ,,, Δ0 ,,, Ξ) -> assumption_context Ξ ->
  forall C args args' T,
    #|args| = context_assumptions Ξ ->
    conv_spine (fun Δ t v A => @cumulSpec0 cf typing Σ Δ Conv t v A) (typing Σ) Γ
      (it_mkProd_or_LetIn (subst_context s2 0 Ξ) C) args args' T ->
    conv_subslet (Σ := Σ) Γ (List.rev args ++ s2) (List.rev args' ++ s2')
      (Δ0 ,,, Ξ).
Proof using wfΣ gaps.
  induction Ξ using ctx_length_rev_ind;
    intros wfΓ Δ0 s2 s2' acc wfΞ hass C args args' T hlen sp.
  - cbn in hlen. destruct args as [|a args]; [|discriminate hlen].
    depelim sp. cbn. exact acc.
  - rename Γ0 into Ξ. rename X into IH.
    assert (ewf : Γ ,,, Δ0 ,,, (Ξ ++ [d]) = Γ ,,, (Δ0 ,, d) ,,, Ξ)
      by (rewrite /app_context -!app_assoc //).
    assert (ectx : Δ0 ,,, (Ξ ++ [d]) = (Δ0 ,, d) ,,, Ξ)
      by (rewrite /app_context -app_assoc //).
    rewrite ewf in wfΞ. rewrite ectx.
    destruct (All_local_env_app_inv wfΞ) as [wfd _].
    destruct (All_local_env_tip wfd) as [wfΔ0 hjd].
    rewrite (subst_context_app' s2 0 [d] Ξ) in sp.
    rewrite it_mkProd_or_LetIn_app in sp.
    rewrite context_assumptions_app in hlen.
    destruct d as [na [b|] A]; cbn in sp, hlen, hjd |- *.
    + exfalso. exact (assumption_context_snoc_def hass).
    + destruct hjd as (_ & sA & hA & _). cbn in hA.
      destruct args as [|a args]; [cbn in hlen; lia|].
      cbn in hlen. depelim sp.
      rename c into hconv.
      assert (hsub : subslet Σ Γ s2 Δ0) by exact (conv_subslet_left acc).
      assert (hsub' : subslet Σ Γ s2' Δ0) by exact (conv_subslet_right acc).
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv a a' (subst0 s2 A) hconv)
        as [hal har0].
      assert (hAl : Σ ;;; Γ |- subst0 s2 A : tSort sA)
        by exact (substitution (Δ := []) hsub hA).
      assert (hAr : Σ ;;; Γ |- subst0 s2' A : tSort sA)
        by exact (substitution (Δ := []) hsub' hA).
      assert (hcA : @cumulSpec0 cf typing Σ Γ Conv (subst0 s2 A) (subst0 s2' A)
                      (tSort sA))
        by exact (typing_subst_congr_list wfΓ acc hA).
      assert (hcA' : @cumulSpec0 cf typing Σ Γ Cumul (subst0 s2 A) (subst0 s2' A)
                       (tSort sA)).
      { eapply cumul_Sym. eapply cumul_Sym. exact hcA. }
      assert (har : Σ ;;; Γ |- a' : subst0 s2' A)
        by exact (type_Cumul Σ Γ a' (subst0 s2 A) (subst0 s2' A) sA har0 hAr hcA').
      pose proof (acc' := conv_subslet_ass Γ Δ0 s2 s2' na A a a' acc hal har hconv).
      rewrite /subst1 subst_it_mkProd_or_LetIn in sp.
      rewrite -(subst_app_context_gen [a] s2 0 Ξ) in sp.
      cbn [List.app] in sp.
      cbn [List.rev]. rewrite -!app_assoc. cbn [List.app].
      exact (IH Ξ ltac:(len; lia) wfΓ (Δ0 ,, vass na A) _ _ acc' wfΞ
               (assumption_context_snoc_ass hass) _ args _ _
               ltac:(cbn; lia) sp).
Qed.

(** The form a consumer uses: a spine walked against a closed telescope. *)
Corollary conv_spine_conv_subslet {Γ} (Ξ : context) {C args args' T} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ) -> assumption_context Ξ ->
  #|args| = context_assumptions Ξ ->
  conv_spine (fun Δ t v A => @cumulSpec0 cf typing Σ Δ Conv t v A) (typing Σ) Γ
    (it_mkProd_or_LetIn Ξ C) args args' T ->
  conv_subslet (Σ := Σ) Γ (List.rev args) (List.rev args') Ξ.
Proof using wfΣ gaps.
  intros wfΓ wfΞ hass hlen sp.
  pose proof (h := conv_spine_conv_subslet_gen Ξ wfΓ [] [] [] (conv_subslet_nil Γ)
                     wfΞ hass C args args' T hlen
                     ltac:(now rewrite subst0_context)).
  rewrite !app_nil_r in h. rewrite /app_context app_nil_r in h. exact h.
Qed.

(* ========================================================================== *)
(** * The declared telescope at two universe instances                        *)
(*                                                                            *)
(*  What [Typing/PCUICSubstCongr.conv_subslet_conv_ctx] takes is a            *)
(*  [conv_ctx_rel]: per declaration, the two types converted AND both typed.  *)
(*  For the case the chain needs, the two contexts are ONE declared telescope *)
(*  at two related universe instances, and the conversion is                  *)
(*  [typing_univ_instance_congr_decl].  Two adjustments are needed and that   *)
(*  is all: the congruence lands in the telescope alone, so it is weakened by *)
(*  the ambient context, and it gives a conversion but no typings, which      *)
(*  [cumulSpec0_typing] reads off it.                                        *)
(* ========================================================================== *)

Lemma cumulSpec0_weaken_ctx_gaps {Γ Ξ pb M N A} :
  wf_local Σ Γ -> wf_local Σ Ξ ->
  @cumulSpec0 cf typing Σ Ξ pb M N A ->
  @cumulSpec0 cf typing Σ (Γ ,,, Ξ) pb M N A.
Proof using wfΣ gaps.
  intros wfΓ wfΞ h.
  destruct (cumulSpec0_typing Σ wfΣ gaps Ξ pb M N A h) as [hM hN].
  exact (cumulSpec0_weaken_ctx wfΓ wfΞ (subject_closed hM) (subject_closed hN)
           (type_closed hM) h).
Qed.

(** The conversion, its two typings, and the weakening, for one term of the
    declared telescope. *)
Lemma conv_typed2_ui {Γ Ξ0 t A c decl u0 u1} :
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ;;; Ξ0 |- t : A ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u0 ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u1 ->
  cmp_universe_instance (compare_universe (global_ext_constraints Σ) Conv) u0 u1 ->
  wf_local Σ Γ -> wf_local Σ (Ξ0@[u0]) ->
  conv_typed2 (Σ := Σ) (Γ ,,, Ξ0@[u0]) Conv t@[u0] t@[u1] A@[u0].
Proof using wfΣ gaps.
  intros look ht cu0 cu1 hcmp wfΓ wfΞ.
  pose proof (hc := typing_univ_instance_congr_decl Σ Ξ0 t A c decl u0 u1
                      wfΣ look ht cu0 cu1 hcmp).
  pose proof (hw := cumulSpec0_weaken_ctx_gaps wfΓ wfΞ hc).
  destruct (cumulSpec0_typing Σ wfΣ gaps _ Conv _ _ _ hw) as [h0 h1].
  exact ((hw, h0), h1).
Qed.

Theorem conv_ctx_rel_subst_instance {Γ} (Ξ : context) {c decl u0 u1} :
  lookup_env Σ.1 c = Some decl ->
  wf_local (Σ.1, universes_decl_of_decl decl) Ξ ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u0 ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u1 ->
  cmp_universe_instance (compare_universe (global_ext_constraints Σ) Conv) u0 u1 ->
  wf_local Σ Γ ->
  conv_ctx_rel (Σ := Σ) Γ (Ξ@[u0]) (Ξ@[u1]).
Proof using wfΣ gaps.
  intros look wfΞ cu0 cu1 hcmp wfΓ.
  induction wfΞ as [|Ξ0 na T wfΞ ih hj|Ξ0 na b T wfΞ ih hj]; [constructor| |].
  - assert (wf0 : wf_local Σ (Ξ0@[u0]))
      by exact (wf_local_subst_instance_decl Σ Ξ0 c decl u0 wfΣ look wfΞ cu0).
    destruct hj as (_ & sT & hT & _). cbn in hT.
    cbn [subst_instance subst_instance_context map_context map map_decl] in *.
    constructor; [exact ih|].
    eapply all_decls_alpha_vass; [reflexivity|].
    exact (conv_typed2_ui (A := tSort sT) look hT cu0 cu1 hcmp wfΓ wf0).
  - assert (wf0 : wf_local Σ (Ξ0@[u0]))
      by exact (wf_local_subst_instance_decl Σ Ξ0 c decl u0 wfΣ look wfΞ cu0).
    destruct hj as (hb & sT & hT & _). cbn in hb, hT.
    cbn [subst_instance subst_instance_context map_context map map_decl] in *.
    constructor; [exact ih|].
    eapply all_decls_alpha_vdef; [reflexivity| |].
    + exact (conv_typed2_ui (A := T) look hb cu0 cu1 hcmp wfΓ wf0).
    + exact (conv_typed2_ui (A := tSort sT) look hT cu0 cu1 hcmp wfΓ wf0).
Qed.

(** Instances preserve assumption contexts; [subst_instance] on a context is a
    [map] and [map_decl] keeps the body's shape. *)
Lemma assumption_context_subst_instance u (Ξ : context) :
  assumption_context Ξ -> assumption_context Ξ@[u].
Proof using Type.
  induction 1 as [|na t Ξ0 h ih]; [constructor|]. cbn. now constructor.
Qed.

(** The composition the chain performs, in one statement: two consecutive
    steps, over the SAME declared telescope at two related instances, compose
    into one relation over the first. *)
Theorem conv_subslet_trans_ui {Γ} (Ξ : context) {c decl u0 u1 s0 s1 s2} :
  lookup_env Σ.1 c = Some decl ->
  wf_local (Σ.1, universes_decl_of_decl decl) Ξ ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u0 ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u1 ->
  cmp_universe_instance (compare_universe (global_ext_constraints Σ) Conv) u0 u1 ->
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ@[u0]) ->
  assumption_context Ξ ->
  conv_subslet (Σ := Σ) Γ s0 s1 (Ξ@[u0]) ->
  conv_subslet (Σ := Σ) Γ s1 s2 (Ξ@[u1]) ->
  conv_subslet (Σ := Σ) Γ s0 s2 (Ξ@[u0]).
Proof using wfΣ gaps.
  intros look wfΞ cu0 cu1 hcmp wfΓ wf0 hass h01 h12.
  eapply conv_subslet_trans; [exact wfΓ|exact wf0|exact h01|].
  eapply conv_subslet_conv_ctx;
    [exact wfΓ|exact wf0|exact (assumption_context_subst_instance u0 Ξ hass)
    |exact (conv_ctx_rel_subst_instance Ξ look wfΞ cu0 cu1 hcmp wfΓ)
    |exact h12].
Qed.

(* ========================================================================== *)
(** * [chain_ind_gen], with the entries as a [conv_subslet]                   *)
(*                                                                            *)
(*  The assembly.  One step of the chain gives a [conv_spine] over the        *)
(*  inductive's declared type ([step_ind_spine], which is [step_ind] with the *)
(*  spine kept instead of collapsed to a [TChain]); a [conv_spine] gives a    *)
(*  [conv_subslet] ([conv_spine_conv_subslet]); and two consecutive           *)
(*  [conv_subslet]s over the telescope at two instances compose               *)
(*  ([conv_subslet_trans_ui]).  The induction over the chain is then only     *)
(*  bookkeeping, and the degenerate step, where the whnf does not move, is    *)
(*  the reason the conclusion is a disjunction rather than a bare relation:   *)
(*  a chain of length zero relates a spine to ITSELF, and nothing in the      *)
(*  hypotheses types that spine, so the reflexive [conv_subslet] is not       *)
(*  available.  A caller that has it collapses the disjunction at once.       *)
(* ========================================================================== *)

Lemma step_ind_spine {Γ X Y i univ args s1} :
  wf_local Σ Γ ->
  whred (Σ := Σ) Γ X (mkApps (tInd i univ) args) ->
  @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s1) ->
  ∑ univ' args',
    whred (Σ := Σ) Γ Y (mkApps (tInd i univ') args')
    × cmp_universe_instance (compare_universe Σ Conv) univ univ'
    × (((univ' = univ) × (args' = args))
       + (∑ mdecl idecl s,
            declared_inductive Σ i mdecl idecl
            × consistent_instance_ext Σ (ind_universes mdecl) univ
            × consistent_instance_ext Σ (ind_universes mdecl) univ'
            × conv_spine (fun Δ t v A => @cumulSpec0 cf typing Σ Δ Conv t v A)
                (typing Σ) Γ (idecl.(ind_type)@[univ]) args args' (tSort s))).
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros wfG hred hst.
  pose proof (halgo := hO8Ty Γ Cumul X Y s1 wfG hst). depelim halgo.
  apply red_typed_tSort in r as ->.
  assert (et' : t' = mkApps (tInd i univ) args).
  { eapply whnf_unique;
      [exact (red_typed_whred r0)|exact w0|exact hred|apply whnf_tInd]. }
  subst t'.
  destruct (conv_whnf_mkApps_tInd_inv c)
    as [[e|(univ' & args' & mdecl & idecl & sp & e & hdecl & hcu & hcu' & hui & hsp)]
       |hirr].
  - subst u'. exists univ, args. split; [exact (red_typed_whred r1)|].
    split; [reflexivity|]. left. now split.
  - subst u'. exists univ', args'. split; [exact (red_typed_whred r1)|].
    split; [exact hui|]. right. exists mdecl, idecl, sp.
    split; [exact hdecl|]. split; [exact hcu|]. split; [exact hcu'|].
    exact (conv_spine_impl hsp (fun Δ t v A h => hO3 Δ Conv t v A h)).
  - exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

Theorem chain_ind_subslet {Γ X Z} (ch : Chain Σ Γ X Z) {i mdecl idecl} :
  declared_inductive Σ i mdecl idecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  forall univ args,
    #|args| = context_assumptions (ind_params mdecl ,,, ind_indices idecl) ->
    whred (Σ := Σ) Γ X (mkApps (tInd i univ) args) ->
  ∑ univ' args',
    whred (Σ := Σ) Γ Z (mkApps (tInd i univ') args')
    × cmp_universe_instance (compare_universe Σ Conv) univ univ'
    × (((univ' = univ) × (args' = args))
       + (consistent_instance_ext Σ (ind_universes mdecl) univ
          × consistent_instance_ext Σ (ind_universes mdecl) univ'
          × conv_subslet (Σ := Σ) Γ (List.rev args) (List.rev args')
              ((ind_params mdecl ,,, ind_indices idecl)@[univ]))).
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros isdecl wfΞ hass wfΓ.
  set (Ξ := ind_params mdecl ,,, ind_indices idecl) in *.
  assert (look : lookup_env Σ.1 (inductive_mind i)
                 = Some (InductiveDecl mdecl)).
  { pose proof (h := isdecl.p1).
    unshelve eapply declared_minductive_to_gen in h; tea. }
  induction ch as [X|X Y Z [s1 stc] ch ih]; intros univ args hlen hred.
  - exists univ, args. split; [exact hred|]. split; [reflexivity|]. left. now split.
  - destruct (step_ind_spine wfΓ hred stc)
      as (univ1 & args1 & hred1 & hui1 & [[-> ->]|(mdecl1 & idecl1 & sc & hdecl1 & hcu & hcu1 & hsp)]).
    + exact (ih univ args hlen hred1).
    + unshelve epose proof (dg := declared_inductive_to_gen isdecl); eauto.
      unshelve epose proof (dg1 := declared_inductive_to_gen hdecl1); eauto.
      destruct (declared_inductive_inj dg dg1) as [emd eid].
      subst mdecl1 idecl1.
      (* the step, as a relation between the two spines *)
      assert (wf0 : wf_local Σ (Ξ@[univ]))
        by exact (wf_local_subst_instance_decl Σ Ξ (inductive_mind i)
                    (InductiveDecl mdecl) univ wfΣ look wfΞ hcu).
      assert (wf1 : wf_local Σ (Ξ@[univ1]))
        by exact (wf_local_subst_instance_decl Σ Ξ (inductive_mind i)
                    (InductiveDecl mdecl) univ1 wfΣ look wfΞ hcu1).
      assert (hassi : forall u, assumption_context Ξ@[u])
        by (intro u; exact (assumption_context_subst_instance u Ξ hass)).
      assert (hlen0 : #|args| = context_assumptions Ξ@[univ])
        by (rewrite context_assumptions_subst_instance; exact hlen).
      pose proof (ear := ind_type_arity (u := univ) isdecl).
      rewrite ear in hsp.
      pose proof (hstep := conv_spine_conv_subslet Ξ@[univ]
                             wfΓ (wf_local_weaken wfΓ wf0) (hassi univ) hlen0 hsp).
      assert (hlen1 : #|args1| = context_assumptions Ξ)
        by (rewrite -(conv_spine_length hsp); exact hlen).
      destruct (ih univ1 args1 hlen1 hred1)
        as (univ2 & args2 & hredZ & hui2 & [[-> ->]|(hcu1' & hcu2 & hrest)]).
      * exists univ1, args1. split; [exact hredZ|]. split; [exact hui1|].
        right. split; [exact hcu|]. split; [exact hcu1|]. exact hstep.
      * exists univ2, args2. split; [exact hredZ|].
        split; [etransitivity; [exact hui1|exact hui2]|].
        right. split; [exact hcu|]. split; [exact hcu2|].
        exact (conv_subslet_trans_ui Ξ look wfΞ hcu hcu1 hui1 wfΓ
                 (wf_local_weaken wfΓ wf0) hass hstep hrest).
Qed.

(** Injectivity of an applied inductive along a chain, with the entries as a
    [conv_subslet] instead of an [All2 (TChain Γ)].  This is
    [chain_tInd_inj_of] at the strength its consumers want. *)
Theorem chain_tInd_inj_subslet {Γ i univ args i' univ' args' mdecl idecl} :
  declared_inductive Σ i mdecl idecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  #|args| = context_assumptions (ind_params mdecl ,,, ind_indices idecl) ->
  Chain Σ Γ (mkApps (tInd i univ) args) (mkApps (tInd i' univ') args') ->
  (i = i')
  × cmp_universe_instance (compare_universe Σ Conv) univ univ'
  × (((univ' = univ) × (args' = args))
     + (consistent_instance_ext Σ (ind_universes mdecl) univ
        × consistent_instance_ext Σ (ind_universes mdecl) univ'
        × conv_subslet (Σ := Σ) Γ (List.rev args) (List.rev args')
            ((ind_params mdecl ,,, ind_indices idecl)@[univ]))).
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros isdecl wfΞ hass wfΓ hlen ch.
  destruct (chain_ind_subslet ch isdecl wfΞ hass wfΓ univ args hlen
              (whred_refl Γ _))
    as (univ2 & args2 & hredZ & hui & hres).
  assert (e : mkApps (tInd i univ2) args2 = mkApps (tInd i' univ') args').
  { eapply whnf_unique;
      [exact hredZ|apply whnf_tInd|apply whred_refl|apply whnf_tInd]. }
  destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
  noconf hhd. subst args2.
  split; [reflexivity|]. split; [exact hui|exact hres].
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(* ========================================================================== *)
(** * The constructor spine, with its conclusion related to the ambient one   *)
(*                                                                            *)
(*  [PCUICConstructSpine.construct_ind_ind_eq] builds the conversion CHAIN     *)
(*  from the constructor's residual conclusion to the type the derivation      *)
(*  ends at, and then throws it away on the injectivity hypothesis.  Here it   *)
(*  is kept: the residual telescope has no assumptions, so it zeta-reduces to  *)
(*  an applied inductive ([telescope_ind_whred_nil]), and [chain_ind_subslet]  *)
(*  turns the chain into a relation between that spine and the ambient one.    *)
(*  [conv_subslet_skipn] then splits off the PARAMETER half, which is the      *)
(*  half [branch_spine_subst_stmt] wants.                                      *)
(* ========================================================================== *)

Lemma ctx_inst_length {P Γ args Δ} :
  ctx_inst P Γ args Δ -> #|args| = context_assumptions Δ.
Proof using Type.
  induction 1; cbn; [reflexivity| |];
    rewrite IHX context_assumptions_subst_telescope //.
Qed.

(** A constructor has as many indices as its inductive, read off [on_cindices]. *)
Lemma cstr_indices_length {ind k mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  #|cstr_indices cdecl| = context_assumptions (ind_indices idecl).
Proof using wfΣ.
  intro declc.
  destruct (on_declared_constructor declc) as [[oni oib] [cunivs [_ onc]]].
  pose proof (h := ctx_inst_length onc.(on_cindices)).
  rewrite context_assumptions_rev context_assumptions_lift_context in h.
  exact h.
Qed.

Theorem construct_ind_spine_conv (hsp : telescope_chain_app Σ)
    {Γ ind k u args ind' u' args' mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args : mkApps (tInd ind' u') args' ->
  (ind = ind')
  × ∑ Δ l s,
      (type_of_constructor mdecl cdecl (ind, k) u
         = it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
      × context_subst Δ args s
      × (#|l| = context_assumptions (ind_params mdecl ,,, ind_indices idecl))
      × (firstn (ind_npars mdecl) (map (subst0 s) l)
         = firstn (ind_npars mdecl) args)
      × cmp_universe_instance (compare_universe Σ Conv) u u'
      × (((u' = u) × (args' = map (subst0 s) l))
         + (consistent_instance_ext Σ (ind_universes mdecl) u
            × consistent_instance_ext Σ (ind_universes mdecl) u'
            × conv_subslet (Σ := Σ) Γ (List.rev (map (subst0 s) l)) (List.rev args')
                ((ind_params mdecl ,,, ind_indices idecl)@[u])
            × conv_subslet (Σ := Σ) Γ
                (skipn #|ind_indices idecl| (List.rev (map (subst0 s) l)))
                (skipn #|ind_indices idecl| (List.rev args'))
                ((ind_params mdecl)@[u]))).
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros declc wfΞ hass wfΓ ht.
  pose proof (typing_construct_app_type ht ind k u args eq_refl) as hcat.
  destruct (construct_app_arity_spine hsp hcat)
    as (mdecl0 & idecl0 & cdecl0 & T0 & declc0 & cu & sp & ch).
  unshelve epose proof (dg := declared_constructor_to_gen declc); eauto.
  unshelve epose proof (dg0 := declared_constructor_to_gen declc0); eauto.
  destruct (declared_constructor_inj dg dg0) as (emd & eid & ecd).
  subst mdecl0 idecl0 cdecl0.
  destruct (type_of_constructor_shape (u := u) declc)
    as (Δ & l & heq & hassΔ & hlenl & hpars).
  rewrite heq in sp.
  (* the residual telescope is exhausted of assumptions *)
  pose proof (ch0 := ch).
  destruct (arity_spine_ind_concl Δ sp) as (Δ' & l' & e0 & hl' & hcount).
  rewrite e0 in ch.
  destruct (ind_telescope_chain_ind_of Γ Δ' ind u l' ind' u' args' ch)
    as (hΔ' & hindeq & _).
  assert (hlenargs : #|args| = context_assumptions Δ) by lia.
  (* the conclusion the spine arrives at, with the substitution it built *)
  destruct (arity_spine_whred_concl Δ hlenargs sp) as (s & hcs & hred0).
  destruct (on_declared_inductive declc.p1) as [oni _].
  assert (hlenl0 : #|l| = context_assumptions (ind_params mdecl ,,, ind_indices idecl)).
  { rewrite hlenl context_assumptions_app.
    rewrite -(onNpars oni) -(cstr_indices_length declc). lia. }
  split; [exact hindeq|].
  exists Δ, l, s. split; [exact heq|]. split; [exact hcs|]. split; [exact hlenl0|].
  split; [exact (hpars args s hcs)|].
  assert (hlen0 : #|map (subst0 s) l|
                  = context_assumptions (ind_params mdecl ,,, ind_indices idecl))
    by (rewrite length_map; exact hlenl0).
  destruct (chain_ind_subslet ch0 declc.p1 wfΞ hass wfΓ u (map (subst0 s) l)
              hlen0 hred0)
    as (univ2 & args2 & hredZ & hui & hres).
  assert (e : mkApps (tInd ind univ2) args2 = mkApps (tInd ind' u') args').
  { eapply whnf_unique;
      [exact hredZ|apply whnf_tInd|apply whred_refl|apply whnf_tInd]. }
  destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
  noconf hhd. subst args2.
  split; [exact hui|].
  destruct hres as [[-> ->]|(hcu & hcu' & hrel)].
  - left. now split.
  - right. split; [exact hcu|]. split; [exact hcu'|]. split; [exact hrel|].
    rewrite subst_instance_app_ctx in hrel.
    relativize #|ind_indices idecl|;
      [exact (conv_subslet_skipn (ind_params mdecl)@[u] (ind_indices idecl)@[u] hrel)
      |now rewrite length_map].
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

End ChainProdInj.
