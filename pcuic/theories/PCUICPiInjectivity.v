(* Distributed under the terms of the MIT license. *)
(** * Injectivity of [tProd] for the typed conversion: a refutation, a repair,
      and an inversion.

    Two named open facts of this branch,
    [PCUICIndSpine.arity_spine_chain_app] and
    [Conversion/PCUICTypeShape.ind_arity_upto_tProd_inv], look like the same
    statement in two disguises.  They are not: the first of them is false.

    - [PCUICIndSpine.arity_spine_chain_app] is FALSE.  Section 2 refutes it
      outright, for EVERY global environment and with no hypothesis at all
      ([arity_spine_chain_app_absurd]).  Its source term [T0] is universally
      quantified, so it may be a beta redex whose contractum is the product;
      [arity_spine] cannot start at a redex, since none of its three
      constructors has an application as its subject, while a one-step
      conversion chain reaches the product by [cumul_beta].  Section 4 of
      Conversion/PCUICSortRelevance.v already built exactly this redex, for a
      sort instead of a product.

    - [Conversion/PCUICTypeShape.ind_arity_upto_tProd_inv] is NOT refutable
      that way, and the difference is the whole point: there the source of the
      chain is constrained to be a telescope over an inductive spine, so it is
      never a redex.  The constraint on the source is the whole difference
      between the two.

    - Section 3 repairs the first.  [arity_chain_app] is
      [arity_spine_chain_app] with [T0] restricted to an ARITY,
      [it_mkProd_or_LetIn Δ (tSort ps)], which is what every use of it in
      PCUICIndSpine.v actually supplies, and [ind_app_arity_spine_from_arity]
      proves [PCUICIndSpine.ind_app_arity_spine] from it, by the same
      three-case induction as PCUICIndSpine.v's with "the spine has arrived at
      an arity" added to the invariant and discharged at the base by
      [ind_arity_eq].  So
      [PCUICIndSpine.ind_params_subslet] rests on a hypothesis that is not
      refutable by the redex above.

      The hypothesis the two clients share is
      [PCUICIndSpine.telescope_chain_app], which is this one with the
      codomain of the telescope left open between the two RIGID shapes that
      occur, a sort (this file, PCUICIndSpine.v) and an applied inductive
      (PCUICConstructSpine.v).  [arity_chain_app_from_telescope] derives
      [arity_chain_app] from it, so everything section 4 establishes about the
      latter holds of the statement actually assumed.

    - Section 4 shows the repair did not trade the difficulty away.  Its
      EMPTY-CHAIN instance is proved outright ([arity_chain_app_refl], and
      [telescope_chain_app_refl] for the shared statement), so what is assumed
      concerns chains of length at least one; and the hypothesis implies both
      halves of what it stands for, that a sort does not chain-convert to a
      product (at an empty telescope) and injectivity of [tProd] on domains
      and codomains (at a one-binder telescope).  The shared statement has the
      same two halves at the other codomain, [telescope_chain_app_ind_not_prod]
      (an applied inductive does not chain-convert to a product either) and
      [telescope_chain_app_ind_tProd_inv].  And the refutation of section 2 is
      run against it and does not go through
      ([telescope_source_not_beta_redex]): a source of the shared statement is
      never a beta redex, since with binders it is not an application and
      without them its function part has a [tInd] under it, not a [tLambda].

    - Sections 5 to 8 are the induction analysis.  [cumulSpec0_tProd_left_inv]
      (section 6) inverts a one-step conversion whose LEFT-hand side is a
      [tProd]: exactly eight of the twenty-nine rules survive, and three of
      the eight ([cumul_PI], [cumul_η_fun], [cumul_η_record]) are refuted by
      three no-confusion facts about what a product may inhabit (section 5).
      [cumulSpec0_tProd_left_inv_sort], next to it, is the same inversion at a
      SORT index, which is what every [cstep] carries: there the two eta rules
      are excluded by the index alone and only [cumul_PI] needs a hypothesis,
      namely [sort_not_irrelevant].  It closes nothing, because [cumul_Cumul]
      leaves the sort index one level down, and the lemma says so;
      each of which section 7 reduces to a statement about a conversion chain
      out of a SORT, by the [prod_typing_chain] analogue of
      [PCUICSortRelevance.sort_typing_chain]; the third of the three is a
      strengthening of [sort_not_irrelevant], not an independent statement.
      What is left is [cumul_Refl] and [cumul_Prod] (which settle the
      question), [cumul_Cumul] and [cumul_Trans] (which only reshuffle, the
      first for free thanks to [Chain] and the second under a size-indexed
      induction) and [cumul_Sym].  Section 8 shows [cumul_Sym] is not
      bookkeeping: the invariant "is syntactically a [tProd]" is FALSE on
      both sides of a single step, and the two orientations imply each other
      through [cumul_Sym], so no choice of direction avoids it.

    - PCUICTelescopeChain.v takes the analysis one step further, on the other
      side: it PROVES [PCUICIndSpine.telescope_chain_app] from three facts
      about the conversion relation alone, [chain_tProd_inj] (injectivity of
      [tProd] along a chain, which is what section 6 inverts one step of),
      [chain_rigid_not_tProd] (sections 5 and 7 at both rigid codomains at
      once) and [letin_sort_inv].  So the telescope, the [arity_spine] and the
      declarations are out of validity's residue, and what is left of it is
      exactly what this file analyses.

    - PCUICInjectivity.v closes that.  It states the injectivity of the TYPE
      CONSTRUCTORS, which is Property 1 of Meven Lennon-Bertrand's "What Does
      It Take to Certify a Conversion Checker?" (FSCD 2025), and proves from
      it [PCUICIndSpine.telescope_chain_app], [chain_tProd_inj] and
      [chain_rigid_not_tProd], so validity's residue is closed and this
      file's subject with it.  The analysis below is what says WHY the
      assumption has to be shaped the way it is: sections 5 to 8 are the
      one-step inversion Property 1 packages, and section 2's beta redex is
      exactly what the [whnf] premises of that statement exclude
      ([beta_redex_not_whnf] there).  Section 8's observation that the
      invariant "is syntactically a [tProd]" is false on both sides of a
      single step is why the assumption is stated over weak head NORMAL forms
      rather than over the subjects.

    Nothing is admitted and this file declares no axiom.  Everything not
    proved is an explicit [Definition] of a statement, used as a hypothesis
    where it is needed. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
     PCUICSubslet PCUICValidity PCUICValidityCase PCUICValidityProj PCUICValidityFull PCUICIndSpine
     PCUICSortRelevance PCUICTypeShape.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * 1. What an [arity_spine] can start at                                   *)
(*                                                                            *)
(*  [arity_spine Γ T args T'] has three constructors, and the only one that    *)
(*  accepts a non-empty [args] asks [T] to be a [tProd] or a [tLetIn].  So a   *)
(*  spine of length one cannot start at an application, and in particular not  *)
(*  at a beta redex.  This is the entire content of the refutation below.      *)
(* ========================================================================== *)

Section SpineHead.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma no_arity_spine_tApp {Γ f b a T1} :
  arity_spine (Σ := Σ) Γ (tApp f b) [a] T1 -> False.
Proof using Type. intros sp. depelim sp. Qed.

Lemma no_arity_spine_tSort {Γ s a T1} :
  arity_spine (Σ := Σ) Γ (tSort s) [a] T1 -> False.
Proof using Type. intros sp. depelim sp. Qed.

End SpineHead.

(* ========================================================================== *)
(** * 2. [arity_spine_chain_app] is false                                     *)
(* ========================================================================== *)

Section Refutation.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition anonR := {| binder_name := nAnon; binder_relevance := Relevant |}.

(** A closed product between two copies of the same sort.  It is all the
    counterexample needs to fill a lambda's body with. *)
Lemma type_prod_sorts {Γ s} :
  wf_local Σ Γ -> wf_sort Σ s ->
  Σ ;;; Γ |- tProd anonR (tSort s) (tSort s)
           : tSort (Sort.sort_of_product (Sort.super s) (Sort.super s)).
Proof using Type.
  intros wfΓ wfs.
  assert (wfs' : wf_sort Σ (Sort.super s)) by now apply wf_sort_super.
  assert (hj : lift_typing typing Σ Γ (j_vass_s anonR (tSort s) (Sort.super s))).
  { refine (tt, existT _ (Sort.super s)
              (type_Sort Σ Γ s wfΓ wfs, conj eq_refl _)).
    apply relevance_super_Relevant. }
  assert (wfΓ' : wf_local Σ (Γ ,, vass anonR (tSort s))).
  { constructor; [exact wfΓ|].
    exact (tt, existT _ (Sort.super s)
             (type_Sort Σ Γ s wfΓ wfs, conj I (relevance_super_Relevant _))). }
  exact (type_Prod Σ Γ anonR (tSort s) (tSort s) _ _ hj
           (type_Sort Σ _ s wfΓ' wfs)).
Qed.

(** The device of the whole file: a well typed beta redex whose contractum is
    a product.  The lambda's body is the closed product above, so it does not
    mention the bound variable and the substitution does nothing.  This is
    section 4 of Conversion/PCUICSortRelevance.v with a product in place of the
    sort, and it says that the LEFT-hand side of a one-step conversion into a
    [tProd] need not be a [tProd], nor have any head former in particular. *)
(** The index of the step is a SORT, which is what [cstep] of
    Conversion/PCUICSortRelevance.v asks for: [cumul_beta] concludes at
    [B {0 := a}], and the [B] supplied here is a sort. *)
Lemma cumul_beta_to_tProd {Γ s} (pb : conv_pb) :
  wf_local Σ Γ -> wf_sort Σ s ->
  ∑ f b s', @cumulSpec0 cf typing Σ Γ pb (tApp f b)
              (tProd anonR (tSort s) (tSort s)) (tSort s').
Proof using Type.
  intros wfΓ wfs.
  assert (wfs' : wf_sort Σ (Sort.super s)) by now apply wf_sort_super.
  assert (wfs'' : wf_sort Σ (Sort.super (Sort.super s))) by now apply wf_sort_super.
  assert (hj : lift_typing typing Σ Γ (j_vass anonR (tSort (Sort.super s)))).
  { exact (tt, existT _ (Sort.super (Sort.super s))
             (type_Sort Σ Γ (Sort.super s) wfΓ wfs',
              conj I (relevance_super_Relevant _))). }
  assert (wfΓ' : wf_local Σ (Γ ,, vass anonR (tSort (Sort.super s)))).
  { constructor; [exact wfΓ|].
    exact (tt, existT _ (Sort.super (Sort.super s))
             (type_Sort Σ Γ (Sort.super s) wfΓ wfs',
              conj I (relevance_super_Relevant _))). }
  eexists _, _, _.
  exact (cumul_beta typing Σ Γ pb anonR (tSort (Sort.super s))
           (tProd anonR (tSort s) (tSort s)) (tSort s)
           (tSort (Sort.sort_of_product (Sort.super s) (Sort.super s))) _
           hj (type_prod_sorts wfΓ' wfs)
           (type_Sort Σ (Γ ,, vass anonR (tSort (Sort.super s)))
              (Sort.sort_of_product (Sort.super s) (Sort.super s)) wfΓ'
              (wf_sort_product wfs' wfs'))
           (type_Sort Σ Γ s wfΓ wfs)).
Qed.

(** The counterexample, in any context and over any sort: the redex above
    reaches a product in one chain step, and [arity_spine] cannot start there.
    The argument applied to the product is one universe lower. *)
Theorem arity_spine_chain_app_false {Γ} (s : sort) :
  wf_local Σ Γ -> wf_sort Σ s -> @arity_spine_chain_app cf Σ -> False.
Proof using Type.
  intros wfΓ wfs H.
  assert (wf0 : wf_sort Σ (Sort.super s)) by now apply wf_sort_super.
  destruct (cumul_beta_to_tProd (Γ := Γ) (s := Sort.super s) Conv wfΓ wf0)
    as [f [b [T st]]].
  assert (ch : Chain Σ Γ (tApp f b)
                 (tProd anonR (tSort (Sort.super s)) (tSort (Sort.super s)))).
  { eapply chain_cons; [|apply chain_nil]. exists T. exact st. }
  destruct (H Γ (tApp f b) anonR (tSort (Sort.super s)) (tSort (Sort.super s))
              (Sort.sort_of_product (Sort.super (Sort.super s))
                                    (Sort.super (Sort.super s)))
              (tSort s) ch (type_prod_sorts wfΓ wf0)
              (type_Sort Σ Γ s wfΓ wfs))
    as [T1 [sp _]].
  exact (no_arity_spine_tApp sp).
Qed.

(** No hypothesis at all: [Sort.type0] is well formed in every environment and
    the empty context is well formed. *)
Corollary arity_spine_chain_app_absurd : @arity_spine_chain_app cf Σ -> False.
Proof using Type.
  exact (arity_spine_chain_app_false (Γ := []) Sort.type0
           localenv_nil (wf_sort_type0 Σ)).
Qed.

End Refutation.

(* ========================================================================== *)
(** * 3. The repair: the same hypothesis, with the source restricted           *)
(*                                                                            *)
(*  Every use of [arity_spine_chain_app] in PCUICIndSpine.v applies it to a    *)
(*  [T0] that the spine has already arrived at, starting from the ARITY of a   *)
(*  declared inductive, [it_mkProd_or_LetIn (params ,,, indices) (tSort _)].   *)
(*  Restricting [T0] to that shape and asking the conclusion to preserve it is *)
(*  exactly what the induction needs, and it is not refutable by section 2,    *)
(*  since a telescope over a sort is never an application.                     *)
(*                                                                            *)
(*  PCUICIndSpine.v assumes [PCUICIndSpine.telescope_chain_app], the same      *)
(*  restriction with the codomain of the telescope left open between the two   *)
(*  RIGID shapes that occur, a sort here and an applied inductive in           *)
(*  PCUICConstructSpine.v, so that the two clients share one hypothesis.       *)
(*  [arity_chain_app] below is its sort reading, in the shape-preserving form, *)
(*  and [arity_chain_app_from_telescope] derives it, which is what carries     *)
(*  section 4's analysis over to the statement actually assumed.               *)
(* ========================================================================== *)

Definition arity_chain_app {cf} (Σ : global_env_ext) : Type :=
  forall Γ Δ ps na A B s a,
    Chain Σ Γ (it_mkProd_or_LetIn Δ (tSort ps)) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ∑ Δ' ps',
      arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (tSort ps)) [a]
                  (it_mkProd_or_LetIn Δ' (tSort ps'))
      × Chain Σ Γ (it_mkProd_or_LetIn Δ' (tSort ps')) (B {0 := a}).

Section Repair.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The shared hypothesis implies this one: instantiate its codomain at the
    sort, and read the shape of the type the spine lands at back off the spine
    itself, which is [PCUICIndSpine.arity_spine_sort].  So nothing section 4
    says about [arity_chain_app] is lost by assuming
    [PCUICIndSpine.telescope_chain_app] instead. *)
Theorem arity_chain_app_from_telescope : telescope_chain_app Σ -> arity_chain_app Σ.
Proof using Type.
  intros h Γ Δ ps na A B s a ch hprod ha.
  destruct (h Γ Δ (tSort ps) na A B s a (inl (rigid_concl_sort ps)) ch hprod ha)
    as [T1 [sp1 ch1]].
  destruct (arity_spine_sort Δ sp1) as [Δ' e]. subst T1.
  exists Δ', ps. exact (sp1, ch1).
Qed.

(** That the declared arity of an inductive, instantiated, is a telescope over
    a sort is [PCUICIndSpine.ind_type_arity]. *)

(** [PCUICIndSpine.ind_app_arity_spine], from the corrected hypothesis.  It is
    the three-case induction of PCUICIndSpine.v with the invariant
    strengthened by "the type the spine has arrived at is an arity", which is
    what makes the hypothesis applicable at the [iat_app] step.  The route
    PCUICIndSpine.v itself takes, from the shared hypothesis, recovers that
    invariant from the spine instead; the two land at the same place. *)
Theorem ind_app_arity_spine_from_arity :
  arity_chain_app Σ -> ind_app_arity_spine Σ.
Proof using wfΣ.
  intros h Γ ind u args T mdecl idecl decli hiat.
  assert (inv : ∑ Δ0 ps0,
    arity_spine (Σ := Σ) Γ (idecl.(ind_type)@[u]) args
                (it_mkProd_or_LetIn Δ0 (tSort ps0))
    × Chain Σ Γ (it_mkProd_or_LetIn Δ0 (tSort ps0)) T).
  { induction hiat as [mdecl' idecl' wfΓ decli' cu
                      |args na A B s a hiat ih hprod ha
                      |args A B s hiat ih hB hc].
    - pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli) as decli_.
      pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli') as decli'_.
      destruct (declared_inductive_inj decli_ decli'_) as [_ e]. subst idecl'.
      exists ((ind_params mdecl ,,, ind_indices idecl)@[u]),
             (idecl.(ind_sort)@[u]).
      rewrite <- (ind_type_arity (u := u) decli).
      split; [constructor|constructor].
    - destruct ih as [Δ0 [ps0 [sp ch]]].
      destruct (h Γ Δ0 ps0 na A B s a ch hprod ha) as [Δ1 [ps1 [sp1 ch1]]].
      exists Δ1, ps1. split; [exact (arity_spine_snoc sp sp1)|exact ch1].
    - destruct ih as [Δ0 [ps0 [sp ch]]]. exists Δ0, ps0. split; [exact sp|].
      eapply chain_snoc; [exact ch|]. exists s. exact hc. }
  destruct inv as [Δ0 [ps0 [sp _]]]. now eexists.
Qed.

(** And so [PCUICIndSpine.ind_params_subslet], which is [hIndParams] of
    PCUICValidityProj.v, is available: this has exactly the type that theorem
    has, with the refuted hypothesis replaced. *)
Theorem ind_params_subslet_from_arity (h : arity_chain_app Σ) :
  @IndParamsStatement cf Σ.
Proof using wfΣ.
  exact (ind_params_subslet (validity_global_of (wfΣ := wfΣ))
           (ind_app_arity_spine_from_arity h)).
Qed.

End Repair.

(* ========================================================================== *)
(** * 4. The repair did not trade the difficulty away                          *)
(*                                                                            *)
(*  Two instances of [arity_chain_app], at a telescope of length zero and of   *)
(*  length one, are the two halves of what it is supposed to contain: that a   *)
(*  sort does not chain-convert to a product, and injectivity of [tProd] on    *)
(*  domains and codomains.  So the hypothesis is not weaker than the fact it   *)
(*  stands for; only its false reading of the source term is gone.            *)
(* ========================================================================== *)

Section ResidueContent.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** [arity_spine] at a product whose codomain is a SORT: the argument is typed
    at the domain and the spine stops there.  The codomain has to be a sort
    and not an arbitrary term, because a spine with no arguments left may
    still unfold head [tLetIn]s. *)
Lemma arity_spine_tProd_sort_inv {Γ n A0 ps a T1} :
  arity_spine (Σ := Σ) Γ (tProd n A0 (tSort ps)) [a] T1 ->
  (Σ ;;; Γ |- a : A0) × (tSort ps = T1).
Proof using Type.
  intros sp. depelim sp. cbn in sp. depelim sp.
  split; [assumption|reflexivity].
Qed.

(** The EMPTY-CHAIN instance of [arity_chain_app] is proved, not assumed: if
    the arity IS the product, its outermost binder is an assumption, the
    argument is applied to it directly, and the codomain telescope is
    instantiated.  This is the analogue of [PCUICTypeShape.ind_arity_tProd_inv],
    and it says the residue is entirely about chains of length at least one. *)
Lemma arity_chain_app_refl {Γ Δ ps na A B s a} :
  it_mkProd_or_LetIn Δ (tSort ps) = tProd na A B ->
  Σ ;;; Γ |- tProd na A B : tSort s ->
  Σ ;;; Γ |- a : A ->
  ∑ Δ' ps',
    arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (tSort ps)) [a]
                (it_mkProd_or_LetIn Δ' (tSort ps'))
    × Chain Σ Γ (it_mkProd_or_LetIn Δ' (tSort ps')) (B {0 := a}).
Proof using Type.
  intros e hprod ha.
  destruct Δ as [|d Δ0 _] using rev_ind.
  - cbn in e. discriminate e.
  - rewrite it_mkProd_or_LetIn_app in e. destruct d as [nd [bd|] td]; cbn in e.
    + discriminate e.
    + noconf e.
      exists (subst_context [a] 0 Δ0), ps.
      assert (esub : (it_mkProd_or_LetIn Δ0 (tSort ps)) {0 := a}
                     = it_mkProd_or_LetIn (subst_context [a] 0 Δ0) (tSort ps)).
      { unfold subst1. rewrite subst_it_mkProd_or_LetIn. reflexivity. }
      split.
      * rewrite it_mkProd_or_LetIn_app. cbn.
        eapply arity_spine_ass; [exact hprod|exact ha|].
        rewrite esub. constructor.
      * rewrite esub. constructor.
Qed.

(** The empty telescope. *)
Theorem arity_chain_app_sort_not_prod :
  arity_chain_app Σ ->
  forall Γ ps na A B s a,
    Chain Σ Γ (tSort ps) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A -> False.
Proof using Type.
  intros h Γ ps na A B s a ch hprod ha.
  destruct (h Γ [] ps na A B s a ch hprod ha) as [Δ' [ps' [sp _]]].
  exact (no_arity_spine_tSort sp).
Qed.

(** The one-binder telescope: injectivity of [tProd], in exactly the form the
    client of the hypothesis needs it.  The domain half moves the argument
    from one product's domain to the other's; the codomain half is the chain
    that survives instantiation. *)
Theorem arity_chain_app_tProd_inv :
  arity_chain_app Σ ->
  forall Γ n A0 ps na A B s a,
    Chain Σ Γ (tProd n A0 (tSort ps)) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    (Σ ;;; Γ |- a : A0) × Chain Σ Γ (tSort ps) (B {0 := a}).
Proof using Type.
  intros h Γ n A0 ps na A B s a ch hprod ha.
  destruct (h Γ [vass n A0] ps na A B s a ch hprod ha) as [Δ' [ps' [sp ch']]].
  destruct (arity_spine_tProd_sort_inv sp) as [ha0 e].
  split; [exact ha0|]. rewrite e. exact ch'.
Qed.

End ResidueContent.

(* ========================================================================== *)
(** * 4b. The same, for the statement the two clients share                   *)
(*                                                                            *)
(*  [PCUICIndSpine.telescope_chain_app] is [arity_chain_app] with the          *)
(*  codomain of the telescope left open between the two rigid shapes, so       *)
(*  everything section 4 says of the latter holds of it through               *)
(*  [arity_chain_app_from_telescope].  Two things have to be checked of the    *)
(*  shared statement itself: that its empty-chain instance is proved rather    *)
(*  than assumed (so that what is assumed concerns chains of length at least   *)
(*  one, at EITHER codomain), and what its new instances contain.  There is    *)
(*  exactly one new instance, the empty telescope at an applied inductive, and *)
(*  it is a no-confusion fact of the same weight as the one at a sort: an      *)
(*  applied inductive does not chain-convert to a product.                     *)
(*                                                                            *)
(*  The beta-redex refutation of section 2 does not reach the shared statement *)
(*  either: its source [it_mkProd_or_LetIn Δ C] is a [tProd] or a [tLetIn]     *)
(*  when [Δ] is not empty, and otherwise a sort or an application whose HEAD   *)
(*  is a [tInd], and [cumul_beta] needs a head [tLambda].                      *)
(* ========================================================================== *)

Section SharedResidueContent.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The EMPTY-CHAIN instance, proved: if the telescope IS the product then its
    outermost binder is an assumption (its codomain being rigid, it cannot be
    the product itself), the argument is applied to it directly and the chain
    that remains is empty.  This is [arity_chain_app_refl] at an arbitrary
    rigid codomain. *)
Lemma telescope_chain_app_refl {Γ Δ C na A B s a} :
  rigid_concl C ->
  it_mkProd_or_LetIn Δ C = tProd na A B ->
  Σ ;;; Γ |- tProd na A B : tSort s ->
  Σ ;;; Γ |- a : A ->
  ∑ T1, arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) [a] T1
        × Chain Σ Γ T1 (B {0 := a}).
Proof using Type.
  intros rc e hprod ha.
  destruct Δ as [|d Δ0 _] using rev_ind.
  - cbn in e. exact (False_rect _ (rigid_concl_not_tProd rc na A B e)).
  - rewrite it_mkProd_or_LetIn_app in e. destruct d as [nd [bd|] td]; cbn in e.
    + discriminate e.
    + noconf e.
      eexists. split.
      * rewrite it_mkProd_or_LetIn_app. cbn.
        eapply arity_spine_ass; [exact hprod|exact ha|constructor].
      * constructor.
Qed.

(** The one instance the sort codomain does not already give: the empty
    telescope at an applied inductive.  [arity_spine] cannot start there
    either, its three constructors asking for a [tProd], a [tLetIn] or an
    empty spine, so the hypothesis says an applied inductive does not
    chain-convert to a product.  This is the exact analogue of
    [arity_chain_app_sort_not_prod], and it is what PCUICConstructSpine.v
    needs at the end of the constructor's telescope. *)
Theorem telescope_chain_app_ind_not_prod :
  telescope_chain_app Σ ->
  forall Γ ind u l na A B s a,
    Chain Σ Γ (mkApps (tInd ind u) l) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A -> False.
Proof using Type.
  intros h Γ ind u l na A B s a ch hprod ha.
  destruct (h Γ [] (mkApps (tInd ind u) l) na A B s a
              (inl (rigid_concl_ind ind u l)) ch hprod ha) as [T1 [sp _]].
  cbn in sp.
  destruct (arity_spine_nonbinder sp
              (fun n0 b0 A0 B0 e =>
                 rigid_concl_not_tLetIn (rigid_concl_ind ind u l) n0 b0 A0 B0 e)
              (fun n0 A0 B0 e =>
                 rigid_concl_not_tProd (rigid_concl_ind ind u l) n0 A0 B0 e))
    as [e _].
  discriminate e.
Qed.

(** [arity_spine] at a product whose codomain is an APPLIED INDUCTIVE: as for
    a sort, the argument is typed at the domain and the spine stops there, the
    codomain being rigid under the substitution the step performs. *)
Lemma arity_spine_tProd_ind_inv {Γ n A0 ind u l a T1} :
  arity_spine (Σ := Σ) Γ (tProd n A0 (mkApps (tInd ind u) l)) [a] T1 ->
  (Σ ;;; Γ |- a : A0) × ((mkApps (tInd ind u) l) {0 := a} = T1).
Proof using Type.
  intros sp. depelim sp. cbn in sp.
  destruct (arity_spine_nonbinder sp
              (fun n0 b0 A1 B1 e =>
                 rigid_concl_not_tLetIn
                   (rigid_concl_subst (rigid_concl_ind ind u l) [a] 0)
                   n0 b0 A1 B1 e)
              (fun n0 A1 B1 e =>
                 rigid_concl_not_tProd
                   (rigid_concl_subst (rigid_concl_ind ind u l) [a] 0)
                   n0 A1 B1 e)) as [_ ->].
  split; [assumption|reflexivity].
Qed.

(** The one-binder telescope at an applied inductive: injectivity of [tProd] on
    both components again, in the form PCUICConstructSpine.v needs it, where
    what survives instantiation is the constructor's own conclusion rather
    than a sort.  With [telescope_chain_app_ind_not_prod] this is the whole of
    what the inductive codomain adds to section 4's analysis. *)
Theorem telescope_chain_app_ind_tProd_inv :
  telescope_chain_app Σ ->
  forall Γ n A0 ind u l na A B s a,
    Chain Σ Γ (tProd n A0 (mkApps (tInd ind u) l)) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    (Σ ;;; Γ |- a : A0)
    × Chain Σ Γ ((mkApps (tInd ind u) l) {0 := a}) (B {0 := a}).
Proof using Type.
  intros h Γ n A0 ind u l na A B s a ch hprod ha.
  destruct (h Γ [vass n A0] (mkApps (tInd ind u) l) na A B s a
              (inl (rigid_concl_ind ind u l)) ch hprod ha) as [T1 [sp ch']].
  cbn in sp.
  destruct (arity_spine_tProd_ind_inv sp) as [ha0 e].
  split; [exact ha0|]. rewrite e. exact ch'.
Qed.

(** Section 2's refutation, run against the shared statement, and it does not
    go through.  The counterexample there feeds the chain a BETA REDEX,
    [tApp (tLambda na A t) a], which is what [cumul_beta] needs on its left.
    A source of [telescope_chain_app] that is an application at all has a
    [tInd] under its function part, never a [tLambda]; and with a non-empty
    telescope it is not an application in the first place.  So no instance of
    the shared statement is refutable that way. *)
Lemma telescope_source_not_beta_redex {Δ C f b} :
  rigid_concl C -> it_mkProd_or_LetIn Δ C = tApp f b ->
  ∑ ind u l, f = mkApps (tInd ind u) l.
Proof using Type.
  intros rc e.
  destruct Δ as [|d Δ0 _] using rev_ind.
  - cbn in e. destruct rc as [[ps ->]|[ind [u [l ->]]]]; [discriminate e|].
    destruct l as [|x l _] using rev_ind; [discriminate e|].
    rewrite mkApps_app in e. cbn in e. noconf e.
    exists ind, u, l. reflexivity.
  - rewrite it_mkProd_or_LetIn_app in e.
    destruct d as [na [bd|] ty]; cbn in e; discriminate e.
Qed.

End SharedResidueContent.

(* ========================================================================== *)
(** * 5. What a product may inhabit: three no-confusion statements            *)
(*                                                                            *)
(*  These are the three premises that exclude [cumul_PI], [cumul_η_fun] and    *)
(*  [cumul_η_record] from the inversion of section 6.  All three say the same  *)
(*  thing in three shapes: the type of a product is a sort.  Section 7         *)
(*  reduces each of them to a statement about conversion CHAINS out of a sort, *)
(*  which is the vocabulary of sections 7 and 8 of                            *)
(*  Conversion/PCUICSortRelevance.v.                                          *)
(* ========================================================================== *)

Definition tProd_not_irrelevant {cf} (Σ : global_env_ext) : Type :=
  forall Γ na A B T,
    Σ ;;; Γ |- tProd na A B : T -> is_irrelevant typing Σ Γ T -> False.

Definition tProd_not_at_prod {cf} (Σ : global_env_ext) : Type :=
  forall Γ na A B na' A' B',
    Σ ;;; Γ |- tProd na A B : tProd na' A' B' -> False.

Definition tProd_not_at_ind {cf} (Σ : global_env_ext) : Type :=
  forall Γ na A B ind u args,
    Σ ;;; Γ |- tProd na A B : mkApps (tInd ind u) args -> False.

(* ========================================================================== *)
(** * 6. One conversion step OUT OF a product                                 *)
(*                                                                            *)
(*  The analogue, for a [tProd] left-hand side, of [cumulSpec0_sorts_inv]      *)
(*  (section 3 of Conversion/PCUICSortRelevance.v).  Of the twenty-nine rules  *)
(*  of [cumulSpec0], twenty-one are excluded by the shape of their left-hand   *)
(*  side alone, with no metatheory: the eleven congruence and universe rules   *)
(*  other than [cumul_Prod] ([cumul_Ind], [cumul_Construct], [cumul_Sort],     *)
(*  [cumul_Const], [cumul_App], [cumul_Lambda], [cumul_LetIn], [cumul_Case],   *)
(*  [cumul_Proj], [cumul_Fix], [cumul_CoFix]) and the ten reduction rules.     *)
(*  Three more, [cumul_PI], [cumul_η_fun] and [cumul_η_record], have an        *)
(*  unconstrained left-hand side and are excluded by the three hypotheses of   *)
(*  section 5.  What survives is [cumul_Refl] and [cumul_Prod] (which settle   *)
(*  the question), [cumul_Trans] and [cumul_Cumul] (which only reshuffle) and  *)
(*  [cumul_Sym].                                                               *)
(* ========================================================================== *)

Section ProdInversion.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma mkApps_snoc_not_tProd t l x na A B : mkApps t (l ++ [x]) <> tProd na A B.
Proof using Type.
  revert t. induction l as [|y l IH]; intros t; cbn; [discriminate|]. apply IH.
Qed.

Lemma mkApps_eq_tProd f l na A B :
  mkApps f l = tProd na A B -> (l = []) * (f = tProd na A B).
Proof using Type.
  destruct l as [|x l] using rev_ind.
  - cbn. intros ->. split; reflexivity.
  - intros h. exfalso. exact (mkApps_snoc_not_tProd f l x na A B h).
Qed.

Ltac not_a_prod :=
  match goal with
  | hm : mkApps _ _ = tProd _ _ _ |- _ =>
      exfalso; apply mkApps_eq_tProd in hm as [_ hm]; discriminate
  end.

Lemma cumulSpec0_tProd_left_inv
  (hPI : tProd_not_irrelevant Σ)
  (hFun : tProd_not_at_prod Σ)
  (hRec : tProd_not_at_ind Σ)
  {Γ pb t u T} (H : @cumulSpec0 cf typing Σ Γ pb t u T) :
  forall na A B, t = tProd na A B ->
      (* Refl *) (u = tProd na A B)
    + ((* Trans *) (∑ v, (@cumulSpec0 cf typing Σ Γ pb (tProd na A B) v T)
                       * (@cumulSpec0 cf typing Σ Γ pb v u T))
    + ((* Sym *)   (@cumulSpec0 cf typing Σ Γ Conv u (tProd na A B) T)
    + ((* Cumul *) (∑ A0, @cumulSpec0 cf typing Σ Γ pb (tProd na A B) u A0)
    +  (* Prod *)  (∑ na' A' B' s1 s2,
                      (u = tProd na' A' B')
                    * (T = tSort (Sort.sort_of_product s1 s2))
                    * (@cumulSpec0 cf typing Σ Γ Conv A A' (tSort s1))
                    * (@cumulSpec0 cf typing Σ (Γ ,, vass na A) pb B B'
                         (tSort s2)))))).
Proof using Type.
  destruct H; intros na0 A0 B0 E; try discriminate; try not_a_prod.
  - (* Trans *) subst. right; left. exists u. exact (H, H0).
  - (* Sym *) subst. right; right; left. exact H.
  - (* Refl *) left. exact E.
  - (* Cumul *) subst. right; right; right; left. exists A. exact H.
  - (* Prod *) noconf E. right; right; right; right.
    exists na', a', b', s1, s2. repeat split; assumption.
  - (* PI *) subst. exfalso. eapply hPI; eassumption.
  - (* eta for functions *) subst. exfalso. eapply hFun; eassumption.
  - (* eta for records *) subst. exfalso. eapply hRec; eassumption.
Qed.


(** The same inversion at a SORT index, which is what every [cstep] of
    Conversion/PCUICSortRelevance.v carries and therefore what every step of
    every [Chain] in this development is.  TWO of the three hypotheses of
    section 5 disappear, and not by being proved: [cumul_η_fun] concludes at a
    [tProd] index and [cumul_η_record] at an applied inductive, so at a sort
    index neither rule can fire at all.  The first clash [depelim] sees by
    itself; the second takes one syntactic step, since [mkApps] is not a
    constructor application.  Nothing has to be said about what a product may
    INHABIT in order to exclude either, which is what [tProd_not_at_prod] and
    [tProd_not_at_ind] were for.  [cumul_PI] survives, and what it then asks
    for is [sort_not_irrelevant] at the step's own index, an already named
    statement (section 2 of Conversion/PCUICSortRelevance.v) rather than a new
    one about products.

    What this does NOT do is confine an INDUCTION to sort indices, and that is
    why it does not close anything.  The [cumul_Cumul] case hands back a
    sub-derivation at an arbitrary index [A0], tied to the sort only by a
    further conversion, so one level down the index is merely CHAIN-CONNECTED
    to a sort and both eta rules are back.  That is exactly why section 7
    states its three no-confusion facts over chains out of a sort rather than
    over sorts, and why the sort index buys nothing there.  The gain is
    confined to the outermost step. *)
Lemma cumulSpec0_tProd_left_inv_sort
  (hPI : forall Γ s, is_irrelevant typing Σ Γ (tSort s) -> False)
  {Γ pb t u s} (H : @cumulSpec0 cf typing Σ Γ pb t u (tSort s)) :
  forall na A B, t = tProd na A B ->
      (* Refl *) (u = tProd na A B)
    + ((* Trans *) (∑ v, (@cumulSpec0 cf typing Σ Γ pb (tProd na A B) v (tSort s))
                       * (@cumulSpec0 cf typing Σ Γ pb v u (tSort s)))
    + ((* Sym *)   (@cumulSpec0 cf typing Σ Γ Conv u (tProd na A B) (tSort s))
    + ((* Cumul *) (∑ A0, @cumulSpec0 cf typing Σ Γ pb (tProd na A B) u A0)
    +  (* Prod *)  (∑ na' A' B' s1 s2,
                      (u = tProd na' A' B')
                    * (tSort s = tSort (Sort.sort_of_product s1 s2))
                    * (@cumulSpec0 cf typing Σ Γ Conv A A' (tSort s1))
                    * (@cumulSpec0 cf typing Σ (Γ ,, vass na A) pb B B'
                         (tSort s2)))))).
Proof using Type.
  depelim H; intros na0 A0 B0 E; try discriminate; try not_a_prod.
  - (* Trans *) subst. right; left. exists u0. exact (H, H0).
  - (* Sym *) subst. right; right; left. exact H.
  - (* Refl *) left. exact E.
  - (* Cumul *) subst. right; right; right; left. exists A. exact H.
  - (* Prod *) noconf E. right; right; right; right.
    exists na', a', b', s1, s2. repeat split; assumption.
  - (* PI: the index is a sort, and a sort is not irrelevant *)
    exfalso. exact (hPI Γ s i).
  - (* eta for records: its index is an applied inductive, not a sort.
       [cumul_η_fun] is gone already, [depelim] having seen the clash between
       [tSort] and [tProd] on its own. *)
    exfalso. destruct (mkApps_nisApp (eq_sym H0) eq_refl) as [e' _].
    discriminate e'.
Qed.

End ProdInversion.

(* ========================================================================== *)
(** * 7. The three no-confusion facts, reduced to chains out of a sort        *)
(*                                                                            *)
(*  [prod_typing_chain] is [PCUICSortRelevance.sort_typing_chain] for a        *)
(*  product subject: the same three-line induction over the typing derivation, *)
(*  where [type_Prod] is the base case and [type_Cumul] is one [chain_snoc].   *)
(*  With it, each of the three hypotheses of section 5 becomes a statement     *)
(*  about a conversion chain whose SOURCE is a sort, which is exactly the      *)
(*  no-confusion layer section 8 of Conversion/PCUICSortRelevance.v names, and *)
(*  the third of them is a strengthening of [sort_not_irrelevant] itself, not  *)
(*  an independent statement: [sort_not_irrelevant_of_chain] derives it.      *)
(* ========================================================================== *)

Definition chain_sort_not_prod {cf} (Σ : global_env_ext) : Type :=
  forall Γ s na A B, Chain Σ Γ (tSort s) (tProd na A B) -> False.

Definition chain_sort_not_ind {cf} (Σ : global_env_ext) : Type :=
  forall Γ s ind u args, Chain Σ Γ (tSort s) (mkApps (tInd ind u) args) -> False.

Definition chain_from_sort_not_irrelevant {cf} (Σ : global_env_ext) : Type :=
  forall Γ s T, Chain Σ Γ (tSort s) T -> is_irrelevant typing Σ Γ T -> False.

Section ProdTypingChain.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma prod_typing_chain {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall na A B, t = tProd na A B -> ∑ s, Chain Σ Γ (tSort s) T.
Proof using Type.
  induction H; intros na0 A0 B0 Ea; try discriminate.
  - (* type_Prod *) eexists. apply chain_nil.
  - (* type_Cumul *)
    destruct (IHtyping1 na0 A0 B0 Ea) as [s0 ch].
    exists s0. eapply chain_snoc; [exact ch|]. exists s. exact c.
Qed.

Theorem tProd_not_at_prod_of :
  chain_sort_not_prod Σ -> tProd_not_at_prod Σ.
Proof using Type.
  intros h Γ na A B na' A' B' hty.
  destruct (prod_typing_chain hty na A B eq_refl) as [s ch].
  exact (h Γ s na' A' B' ch).
Qed.

Theorem tProd_not_at_ind_of :
  chain_sort_not_ind Σ -> tProd_not_at_ind Σ.
Proof using Type.
  intros h Γ na A B ind u args hty.
  destruct (prod_typing_chain hty na A B eq_refl) as [s ch].
  exact (h Γ s ind u args ch).
Qed.

Theorem tProd_not_irrelevant_of :
  chain_from_sort_not_irrelevant Σ -> tProd_not_irrelevant Σ.
Proof using Type.
  intros h Γ na A B T hty hirr.
  destruct (prod_typing_chain hty na A B eq_refl) as [s ch].
  exact (h Γ s T ch hirr).
Qed.

(** And the third is a strengthening of an already isolated hypothesis, not a
    new one: its empty-chain instance is [sort_not_irrelevant]. *)
Lemma sort_not_irrelevant_of_chain :
  chain_from_sort_not_irrelevant Σ ->
  forall Γ s, is_irrelevant typing Σ Γ (tSort s) -> False.
Proof using Type.
  intros h Γ s hirr. exact (h Γ s (tSort s) (chain_nil Σ Γ (tSort s)) hirr).
Qed.

End ProdTypingChain.

(* ========================================================================== *)
(** * 8. Where the induction breaks                                           *)
(*                                                                            *)
(*  Section 6 leaves five rules.  [cumul_Refl] and [cumul_Prod] settle the     *)
(*  question outright; [cumul_Cumul] only changes the type index, and the      *)
(*  [Chain] of Conversion/PCUICSortRelevance.v was introduced precisely so     *)
(*  that this is free; [cumul_Trans] splits into two sub-derivations at the    *)
(*  same index, both smaller, so a size-indexed induction                      *)
(*  (PCUICCumulSize.v) handles it as long as the invariant is preserved.       *)
(*                                                                            *)
(*  That leaves [cumul_Sym], and the two theorems below say it is not a        *)
(*  bookkeeping problem: the invariant "is syntactically a [tProd]" is FALSE   *)
(*  on both sides of a single conversion step.                                 *)
(*                                                                            *)
(*  - [step_into_tProd_absurd]: the left-hand side of a step INTO a product    *)
(*    need not be a product.  The witness is the beta redex of section 2, at   *)
(*    [Conv].                                                                  *)
(*  - [step_out_of_tProd_absurd]: nor need the right-hand side of a step OUT   *)
(*    OF a product be one.  The witness is the same redex, reached backwards   *)
(*    through [cumul_Sym].                                                     *)
(*                                                                            *)
(*  So no orientation of the statement escapes: [cumulSpec0] is symmetric at   *)
(*  [Conv] by [cumul_Sym], and every reduction rule read backwards through it  *)
(*  puts a redex where a product was.  The invariant that could work is not    *)
(*  "is a [tProd]" but "weak-head reduces to a [tProd]", which is stable under *)
(*  the reduction rules in both directions.  Carrying THAT through             *)
(*  [cumul_App], [cumul_Case] and [cumul_Proj] needs the same statement for    *)
(*  every other head former at the same time, since the head of an eliminator  *)
(*  is decided by its scrutinee: that simultaneous statement is the branch's   *)
(*  (O8), and it is what upstream obtains from confluence of the untyped       *)
(*  reduction and logrel-mltt from its logical relation.  This is the same     *)
(*  conclusion section 8 of Conversion/PCUICSortRelevance.v reaches for sorts. *)
(* ========================================================================== *)

Definition step_into_tProd {cf} (Σ : global_env_ext) : Type :=
  forall Γ t na A B T,
    @cumulSpec0 cf typing Σ Γ Conv t (tProd na A B) T ->
    ∑ na' A' B', t = tProd na' A' B'.

Definition step_out_of_tProd {cf} (Σ : global_env_ext) : Type :=
  forall Γ na A B u T,
    @cumulSpec0 cf typing Σ Γ Conv (tProd na A B) u T ->
    ∑ na' A' B', u = tProd na' A' B'.

Section Breakage.
Context {cf : checker_flags} {Σ : global_env_ext}.

Theorem step_into_tProd_absurd : step_into_tProd Σ -> False.
Proof using Type.
  intros H.
  destruct (cumul_beta_to_tProd (Γ := []) (s := Sort.type0) Conv
              localenv_nil (wf_sort_type0 Σ)) as [f [b [T st]]].
  destruct (H [] (tApp f b) anonR (tSort Sort.type0) (tSort Sort.type0)
              (tSort T) st)
    as [na' [A' [B' e]]].
  discriminate e.
Qed.

Theorem step_out_of_tProd_absurd : step_out_of_tProd Σ -> False.
Proof using Type.
  intros H.
  destruct (cumul_beta_to_tProd (Γ := []) (s := Sort.type0) Conv
              localenv_nil (wf_sort_type0 Σ)) as [f [b [T st]]].
  destruct (H [] anonR (tSort Sort.type0) (tSort Sort.type0) (tApp f b) (tSort T)
              (cumul_Sym typing Σ [] Conv (tApp f b)
                 (tProd anonR (tSort Sort.type0) (tSort Sort.type0)) (tSort T) st))
    as [na' [A' [B' e]]].
  discriminate e.
Qed.

(** The two are not independent: at [Conv] each gives the other, through
    [cumul_Sym].  So flipping the orientation of the statement cannot help,
    and this is why the [cumul_Sym] case of [cumulSpec0_tProd_left_inv] is not
    dischargeable by an inversion on the other side. *)
Theorem step_into_tProd_of_out : step_out_of_tProd Σ -> step_into_tProd Σ.
Proof using Type.
  intros h Γ t na A B T st.
  exact (h Γ na A B t T (cumul_Sym typing Σ Γ Conv t (tProd na A B) T st)).
Qed.

Theorem step_out_of_tProd_of_into : step_into_tProd Σ -> step_out_of_tProd Σ.
Proof using Type.
  intros h Γ na A B u T st.
  exact (h Γ u na A B T (cumul_Sym typing Σ Γ Conv (tProd na A B) u T st)).
Qed.

End Breakage.
