(* Distributed under the terms of the MIT license. *)
(** * The [cn_Fix] and [cn_CoFix] cases of (O5), symmetry of the algorithmic
      conversion.

    The two cases are closed INSIDE the mutual induction of
    Conversion/PCUICAlgoConvSym.v, by [cn_Fix_sym] and [cn_CoFix_sym] below,
    so neither rule is parked as a hypothesis there.

    ** What the swap costs

    [cn_Fix] infers [decl.(dtype)] for the [decl] found at [idx] in [mfix].
    [All2_nth_error_Some] on the rule's [cumul_mfixpoint] premise produces the
    declaration [d'] at [idx] in [mfix'], and the FIRST component of that
    element is already the residual comparison
    [Σ ;;; Γ ⊢ decl.(dtype) ≤A[Conv] d'.(dtype) : tSort s].  So the residual
    is free; the work is rebuilding [cumul_mfixpoint] the other way round.

    Every other premise of [cn_Fix] is carried twice by the rule, once at
    [mfix] and once at [mfix'], so the swapped rule finds them all.  The
    [cumul_mfixpoint] premise is the only one that has to be transported, and
    of its four components the [rarg] equation and the binder annotation are
    symmetric outright.  What remains is:

    - the [dtype] comparisons, which need SYMMETRY of the checking layer;
    - the [dbody] comparisons, which need symmetry AND two transports:
      [cumul_mfixpoint] states them in [Γ ,,, fix_context mfix] at the type
      [lift0 #|fix_context mfix| d.(dtype)], and the swapped rule wants them
      in [Γ ,,, fix_context mfix'] at [lift0 #|fix_context mfix'| d'.(dtype)].

    The two transports are what this file actually proves.  The context move
    is (O12), [conv_ctx_change] of Conversion/PCUICAlgoConvCtx.v, fed with the
    [cumul_ctx] between the two fixpoint contexts built here in
    [cumul_ctx_fix_context].  The type move is (O4) applied to the WEAKENED
    [dtype] comparison, [weakening_conv_check_0] of
    Conversion/PCUICAlgoConvRename.v.  Both fixpoint contexts consist only of
    [vass], so the [ctx_bodies_eq] that (O12) also wants is immediate.

    ** Why neither case is parked as a hypothesis

    Symmetry of the sub-comparisons is exactly the INDUCTION HYPOTHESIS of the
    mutual induction of PCUICAlgoConvSym.v.  A hypothesis stated on the BARE
    derivation throws that induction hypothesis away, so proving it standalone
    could only get it back by assuming symmetry, which is the conclusion of
    the file that would consume it.  The bare-derivation forms [hFixSym] and
    [hCoFixSym] therefore live in PCUICAlgoConvSym.v, after symmetry is
    proved, and nothing consumes them.

    Everything here is free of any symmetry assumption.  [fix_swap_data] names
    what the swap consumes, and [cumul_mfixpoint_swap], [cn_Fix_sym] and
    [cn_CoFix_sym] take it as DATA.  [cn_Fix_sym] and [cn_CoFix_sym] take the
    premises of their rule one by one and conclude the motive, so they are
    exactly the two cases of the induction, callable from inside it with
    [IHcm] supplying the backward halves of [fix_swap_data], the way
    Conversion/PCUICAlgoConvCtx.v reads its own. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICGuardCondition
     PCUICCumulTyping PCUICWeakeningTyp PCUICContextConversionTyp.
(** [PCUICNormal] first: both it and [PCUICNormalLegacy] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICNormalLegacy PCUICSortRelevance PCUICAlgoConv PCUICAlgoConvProps
     PCUICAlgoConvCtx PCUICAlgoConvRename PCUICAlgoConvType PCUICRecordEta
     PCUICValidity PCUICValidityFull PCUICAlgoConvSound
     PCUICOpenStatements PCUICSoundnessOf
     PCUICValidityProj
     PCUICIndSpine.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section FixSymmetry.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(* ========================================================================== *)
(** * Reading a fixpoint context                                              *)
(* ========================================================================== *)

(** [fix_context m] is [rev (mapi (fun i d => vass (dname d) (lift0 i (dtype d))) m)],
    so the declaration at DEPTH [n] is the one built from the entry at index
    [#|m| - S n], and it is lifted by exactly that index. *)
Lemma fix_context_nth_error {mfix n} :
  n < #|mfix| ->
  ∑ d, (nth_error mfix (#|mfix| - S n) = Some d)
       × (nth_error (fix_context mfix) n
          = Some (vass d.(dname) (lift0 (#|mfix| - S n) d.(dtype)))).
Proof using Type.
  intro hn. unfold fix_context.
  assert (hlen : #|mapi (fun i d => vass d.(dname) (lift0 i d.(dtype))) mfix|
                 = #|mfix|) by apply mapi_length.
  rewrite nth_error_rev_inv; [now rewrite hlen|].
  rewrite hlen nth_error_mapi.
  destruct (nth_error mfix (#|mfix| - S n)) as [d|] eqn:e.
  - exists d. now split.
  - exfalso. apply nth_error_None in e. lia.
Qed.

(** Every declaration of a fixpoint context is an assumption. *)
Lemma fix_context_assumptions {mfix} :
  All (fun d => decl_body d = None) (fix_context mfix).
Proof using Type.
  unfold fix_context. apply All_rev, All_mapi.
  apply forall_nth_error_Alli. intros i x _. reflexivity.
Qed.

(** Two contexts of assumptions of the same length store the same bodies, so
    (O12)'s third hypothesis is immediate at the two fixpoint contexts. *)
Lemma ctx_bodies_eq_assumptions {Γ Δ Δ'} :
  #|Δ| = #|Δ'| ->
  All (fun d => decl_body d = None) Δ ->
  All (fun d => decl_body d = None) Δ' ->
  ctx_bodies_eq (Γ ,,, Δ) (Γ ,,, Δ').
Proof using Type.
  intros elen aΔ aΔ' i. unfold app_context.
  destruct (Nat.ltb_spec i #|Δ|) as [hi|hi].
  - rewrite nth_error_app_lt; [exact hi|].
    rewrite nth_error_app_lt; [lia|].
    destruct (nth_error Δ i) as [d|] eqn:e1;
      [|apply nth_error_None in e1; lia].
    destruct (nth_error Δ' i) as [d'|] eqn:e2;
      [|apply nth_error_None in e2; lia].
    cbn. rewrite (nth_error_all e1 aΔ) (nth_error_all e2 aΔ'). reflexivity.
  - rewrite nth_error_app_ge; [exact hi|].
    rewrite nth_error_app_ge; [lia|].
    now rewrite elen.
Qed.

Lemma ctx_bodies_eq_fix_context {Γ mfix mfix'} :
  #|mfix| = #|mfix'| ->
  ctx_bodies_eq (Γ ,,, fix_context mfix) (Γ ,,, fix_context mfix').
Proof using Type.
  intro e. apply ctx_bodies_eq_assumptions.
  - now rewrite !fix_context_length.
  - apply fix_context_assumptions.
  - apply fix_context_assumptions.
Qed.

(* ========================================================================== *)
(** * The context relation between two fixpoint contexts                      *)
(* ========================================================================== *)

(** The declaration at depth [n] of [fix_context mfix'] is [lift0 i] of a
    [dtype], with [i] the length of what lies below it, so the comparison of
    the two [dtype]s in [Γ] is transported into place by [cc_lift_cumul], and
    its typing decoration by [cc_lift_typing]. *)
Lemma cumul_ctx_fix_context {Γ mfix mfix'} :
  wf_local Σ Γ ->
  wf_local Σ (Γ ,,, fix_context mfix') ->
  All2 (fun dn dold =>
          (∑ s, (Σ ;;; Γ ⊢ dn.(dtype) ≤S[Cumul] dold.(dtype) : tSort s)
                × (Σ ;;; Γ |- dold.(dtype) : tSort s))
          × eq_binder_annot dn.(dname) dold.(dname)) mfix' mfix ->
  cumul_ctx Σ (Γ ,,, fix_context mfix') (Γ ,,, fix_context mfix).
Proof using wfΣ.
  intros wfΓ wfx' hall.
  assert (elen : #|mfix'| = #|mfix|) by exact (All2_length hall).
  apply All2_fold_app; [exact (cumul_ctx_pb_refl wfΓ)|].
  apply All2_fold_from_nth_error; [now rewrite !fix_context_length|].
  intros n x1 x2 hn e1 e2.
  rewrite fix_context_length in hn.
  destruct (fix_context_nth_error (mfix := mfix') hn) as (dn & hd1 & he1).
  destruct (fix_context_nth_error (mfix := mfix) (n := n)) as (dold & hd2 & he2);
    [lia|].
  rewrite he1 in e1. noconf e1.
  rewrite he2 in e2. noconf e2.
  destruct (All2_nth_error_Some _ _ hall hd1) as (dold' & hd2' & hpay).
  rewrite -elen in hd2. rewrite hd2 in hd2'. noconf hd2'.
  destruct hpay as ((s & hcum & hty) & hna).
  (* the two lengths below the declaration coincide, and dropping them from
     the target context leaves [Γ] *)
  set (i := #|mfix'| - S n) in *.
  assert (wfΔ : wf_local Σ (Γ ,,, skipn (S n) (fix_context mfix')))
    by (eapply All_local_env_app_skipn; exact wfx').
  assert (hlenΔ : #|skipn (S n) (fix_context mfix')| = i)
    by (rewrite length_skipn fix_context_length; reflexivity).
  assert (hskip : skipn i (Γ ,,, skipn (S n) (fix_context mfix')) = Γ)
    by (apply skipn_all_app_eq; now rewrite hlenΔ).
  unfold All_over.
  apply (all_decls_alpha_vass (s := s)); [exact hna|].
  split.
  - assert (X := cc_lift_cumul (Γ' := Γ ,,, skipn (S n) (fix_context mfix'))
                   (n := i) (pb := Cumul) wfΔ ltac:(rewrite length_app; lia)
                   ltac:(rewrite hskip; exact hcum)).
    cbn in X. rewrite -elen. exact X.
  - assert (X := cc_lift_typing (Γ' := Γ ,,, skipn (S n) (fix_context mfix'))
                   (n := i) wfΔ ltac:(rewrite length_app; lia)
                   ltac:(rewrite hskip; exact hty)).
    cbn in X. rewrite -elen. exact X.
Qed.

(* ========================================================================== *)
(** * Moving a body comparison to the other fixpoint context                  *)
(* ========================================================================== *)

(** The hypotheses borrowed from the section of Conversion/PCUICAlgoConvSym.v.
    Named there exactly as here. *)

(** The validity residue bundled in PCUICCumulTyping.v, which every client of
    [cumulSpec0_typing] has to supply.  [gaps] of PCUICAlgoConvSym.v. *)
Context (gaps : cumul_typing_gaps Σ).

(** (O4) is PROVED, as [conv_type_conv] of Conversion/PCUICAlgoConvType.v.
    What follows is that theorem's own hypotheses, so that this file can apply
    it instead of restating its conclusion.  Every one of them is a statement
    the development already assumes somewhere else. *)

(** A term is not both relevant and irrelevant;
    [relevance_exclusive] of Conversion/PCUICNormalLegacy.v. *)
Context (hrel : relevance_exclusive Σ).

(** What separates [wh_iota_irrel] from [whne_tCase_irrel], and what moves
    their guard along a context change. *)
Context (hTest : IrrelevantCaseTestConsistent Σ).

(** And what moves them along a renaming, which weakening is an instance
    of. *)
Context (hDCR : DeepCaseDataRename Σ).

(** A sort is never itself of an irrelevant sort;
    [no_sort_at_sProp] of Conversion/PCUICSortRelevance.v. *)
Context (hSort : @no_sort_at_sProp cf Σ).

(** The relevance of the sort a type is typed at does not depend on which
    sorting derivation is used. *)
Context (hRelUniq : RelSortUniqueStatement Σ).

(** The ONE residue that both "a constructor spine is not a type" and "a bare
    cofixpoint is not a type" reduce to; [arity_reach_not_sort] of
    PCUICRecordEta.v, section 4. *)
Context (hArityReach : @arity_reach_not_sort cf Σ).

(** [NoCtorAtSortStatement] of Conversion/PCUICOpenStatements.v, PROVED. *)
Let hConstr : NoCtorAtSortStatement Σ :=
  @no_constructor_at_sort_from_reach cf Σ wfΣ hArityReach.

(** [CoFixTyStatement] of Conversion/PCUICOpenStatements.v, PROVED. *)
Let hCoFixTy : CoFixTyStatement Σ :=
  @no_cofix_at_sort_from_reach cf Σ hArityReach.

(** (O3) at the two checking layers is PROVED, as [algo_impl_spec_check_of]
    and [algo_impl_spec_whnf_of] of Conversion/PCUICSoundnessOf.v, which read
    the first two projections off [algo_impl_spec_all] of
    Conversion/PCUICAlgoConvSound.v.  What follows is those two definitions'
    own hypotheses, so that this file can apply them instead of restating
    their conclusions.  Every one of them is a statement the development
    already assumes somewhere else. *)

(** What VALIDITY costs, and the only validity hypothesis of this section.
    PCUICValidityFull.v runs the validity induction with [isType] as its
    predicate, filling all five global head cases, so validity is no longer a
    source of debt: what is left is [telescope_chain_app], one application step
    down a telescope over a rigid codomain, which is injectivity of [tProd] for
    the typed conversion.  Conversion/PCUICTypeShape.v and PCUICConstructSpine.v
    park the same fact at other codomains.  (O10)'s
    [ind_spine_inversion] and [record_eta_typing] are reconstructed from it, so
    neither of those is assumed. *)
(** What is left of validity: the sort of a PROJECTION's instantiated type,
    from the scrutinee's typing.  Validity itself is a theorem of this branch
    ([PCUICValidityFull.validity_global_of]); this is what [type_Proj] carrying
    that typing leaves open, and it is strictly weaker than the
    [telescope_chain_app_env] that used to stand here.  Section 120 of
    TO_REVIEW.md. *)
(** [ValidityProjStatement] used to stand here.  It is a THEOREM now,
    [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope facts
    below and validity; section 129 of TO_REVIEW.md. *)

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/PCUICAlgoConvSound.v. *)
Context (hBeta : beta_obligation Σ)
        (hRelIdx : relevance_indices_independent Σ)
        (hIotaIdx : iota_irrel_indices_independent Σ).

(** (O10)'s two telescope facts, [ctor_param_telescope] and
    [record_proj_telescope] of PCUICRecordEta.v, and its third half,
    [record_eta_ctor_spine] of Conversion/PCUICAlgoConvSound.v. *)
Context (hCtorParams : @ctor_param_telescope cf Σ)
        (hRecordProj : @record_proj_telescope cf Σ)
        (hCtorSpine : record_eta_ctor_spine Σ).

(** [wh_iota_irrel] guards on the deep test and [cumul_iota_irrel] on a
    declarative conversion; this maps one onto the other. *)
Context (hDeepSound : DeepTypeComparisonSound Σ).

(** (O14) of Conversion/PCUICAlgoConv.v, in the consequence form [cd_ne]
    consumes: the type at which a NEUTRAL comparison holds may be replaced by
    any type of its left side.  It is the only thing (O3) needs beyond (O2)
    and (O10). *)
Context (hO14 : @ConvTypeIndependenceStatement cf).

(** [AlgoImpliesSpecCheckStatement] of Conversion/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
Let hO3A : AlgoImpliesSpecCheckStatement Σ :=
  @algo_impl_spec_check_of cf Σ wfΣ hBeta hRelIdx hIotaIdx hDeepSound hCtorParams hRecordProj hCtorSpine hO14.

(** [AlgoImpliesSpecWhnfStatement] of Conversion/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
Let hO3D : AlgoImpliesSpecWhnfStatement Σ :=
  @algo_impl_spec_whnf_of cf Σ wfΣ hBeta hRelIdx hIotaIdx hDeepSound hCtorParams hRecordProj hCtorSpine hO14.

(** The [cd_Construct] re-indexing of (O4). *)
Context (hConstructReindex : ConstructReindexStatement Σ).

(** The [cd_CoFix] re-indexing of (O4). *)
Context (hCoFixReindex : CoFixReindexStatement Σ).

(** The [cd_eta_record] residue of (O4). *)
Context (hProjIndices : ProjIndicesStatement Σ).

(** [AlgoTypeConversionAtStatement] of Conversion/PCUICOpenStatements.v,
    PROVED here rather than assumed: it is [conv_type_conv] of
    Conversion/PCUICAlgoConvType.v at this [Σ]. *)
Let hO4 : AlgoTypeConversionAtStatement Σ :=
  fun Γ pb t u A B s d hB hT =>
    @conv_type_conv cf Σ wfΣ hrel hTest gaps hSort hRelUniq hArityReach
      hBeta hRelIdx hIotaIdx hCtorParams hRecordProj hCtorSpine hDeepSound hO14
      hConstructReindex hCoFixReindex hProjIndices
      Γ pb t u A B s d hB hT.

(** Both sides of a type comparison are types at the index; [conv_check_typed]
    of PCUICAlgoConvSym.v, repeated here so that this file does not depend on
    that one. *)
Lemma conv_check_typed {Γ pb A B S} :
  Σ ;;; Γ ⊢ A ≤A[pb] B : tSort S ->
  (Σ ;;; Γ |- A : tSort S) × (Σ ;;; Γ |- B : tSort S).
Proof using wfΣ gaps hO3A.
  intro h.
  exact (cumulSpec0_typing Σ wfΣ gaps Γ pb A B (tSort S) (hO3A _ _ _ _ _ h)).
Qed.

(** The transport the swap needs, in one step.  The comparison arrives in
    [Γ ,,, fix_context mfix] at [lift0 #|fix_context mfix| d.(dtype)] and has
    to leave in [Γ ,,, fix_context mfix'] at
    [lift0 #|fix_context mfix'| d'.(dtype)].

    The context move is (O12).  The type move is (O4) at the WEAKENED [dtype]
    comparison: the two fixpoint contexts have the same length, so both types
    are [lift0 #|mfix'|] of something, and weakening the comparison of the two
    [dtype]s over [fix_context mfix'] is exactly the [≤A[Cumul]] that (O4)
    consumes. *)
Lemma conv_check_move_body {Γ mfix mfix' d d' s} :
  wf_local Σ (Γ ,,, fix_context mfix') ->
  cumul_ctx Σ (Γ ,,, fix_context mfix') (Γ ,,, fix_context mfix) ->
  #|mfix| = #|mfix'| ->
  Σ ;;; Γ ⊢ d.(dtype) ≤A[Conv] d'.(dtype) : tSort s ->
  Σ ;;; Γ ,,, fix_context mfix ⊢ d'.(dbody) ≤A[Conv] d.(dbody)
    : lift0 #|fix_context mfix| d.(dtype) ->
  Σ ;;; Γ ,,, fix_context mfix' ⊢ d'.(dbody) ≤A[Conv] d.(dbody)
    : lift0 #|fix_context mfix'| d'.(dtype).
Proof using wfΣ gaps hO3A hO4 hDCR.
  intros wfx' hc elen hty hbod.
  (* (O12): the same comparison, at the same type, in the other context *)
  assert (hbod' : Σ ;;; Γ ,,, fix_context mfix' ⊢ d'.(dbody) ≤A[Conv] d.(dbody)
                    : lift0 #|fix_context mfix| d.(dtype)).
  { eapply (conv_ctx_change);
      [exact hc|exact wfx'
      |exact (ctx_bodies_eq_fix_context (Γ := Γ) (eq_sym elen))|exact hbod]. }
  clear hbod hc.
  rewrite !fix_context_length in hbod' |- *.
  rewrite elen in hbod'.
  (* (O4): the index moves from [lift0 n d.(dtype)] to [lift0 n d'.(dtype)] *)
  eapply hO4; [exact hbod'| |].
  - assert (X := weakening Σ Γ (fix_context mfix') d'.(dtype) (tSort s)
                   wfΣ wfx' (conv_check_typed hty).2).
    rewrite fix_context_length in X. exact X.
  - assert (X := weakening_conv_check_0 hDCR (Γ' := fix_context mfix') wfx' hty).
    rewrite fix_context_length in X.
    exact X.
Qed.

(* ========================================================================== *)
(** * Swapping a [cumul_mfixpoint]                                            *)
(* ========================================================================== *)

Lemma All2_swap {A B} {R : A -> B -> Type} {l l'} :
  All2 (fun x y => R y x) l' l -> All2 R l l'.
Proof using Type. induction 1; now constructor. Qed.

(** What the swap consumes: for each paired declaration, the comparison of the
    two [dtype]s BOTH WAYS, the comparison of the two [dbody]s the other way
    round in the LEFT fixpoint context at the LEFT type, and the two equations.

    This is exactly what the [cn_Fix] case of the mutual induction of
    PCUICAlgoConvSym.v has in hand: the forward halves are the rule's
    [cumul_mfixpoint] premise, the backward halves are [IHcm].  Taking it as
    data is what keeps everything below [cn_Fix_sym] free of any symmetry
    assumption. *)
Definition fix_swap_data Γ mfix mfix' :=
  All2 (fun d d' =>
      ∑ s, (Σ ;;; Γ ⊢ d.(dtype) ≤A[Conv] d'.(dtype) : tSort s)
         × (Σ ;;; Γ ⊢ d'.(dtype) ≤A[Conv] d.(dtype) : tSort s)
         × (Σ ;;; Γ ,,, fix_context mfix ⊢ d'.(dbody) ≤A[Conv] d.(dbody)
              : lift0 #|fix_context mfix| d.(dtype))
         × (d.(rarg) = d'.(rarg))
         × eq_binder_annot d.(dname) d'.(dname)) mfix mfix'.

(** The whole content of the two cases.  Nothing here assumes symmetry. *)
Lemma cumul_mfixpoint_swap {Γ mfix mfix'} :
  wf_local Σ Γ ->
  wf_local Σ (Γ ,,, fix_context mfix') ->
  fix_swap_data Γ mfix mfix' ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix' mfix.
Proof using wfΣ gaps hO3A hO4 hDCR.
  intros wfΓ wfx' hall.
  assert (elen : #|mfix| = #|mfix'|) by exact (All2_length hall).
  (* the context relation, out of the FORWARD [dtype] comparisons *)
  assert (hc : cumul_ctx Σ (Γ ,,, fix_context mfix') (Γ ,,, fix_context mfix)).
  { eapply cumul_ctx_fix_context; [exact wfΓ|exact wfx'|].
    apply All2_swap. eapply All2_impl; [exact hall|].
    intros d d' (s & hfw & _ & _ & _ & hna).
    split; [|now symmetry].
    exists s. split.
    - apply cumul_Sym. exact (hO3A _ _ _ _ _ hfw).
    - exact (conv_check_typed hfw).1. }
  apply All2_swap. eapply All2_impl; [exact hall|].
  intros d d' (s & hfw & hsym & hbod & hrarg & hna).
  exists s. split; [exact hsym|].
  split; [|split; [now symmetry|now symmetry]].
  eapply conv_check_move_body;
    [exact wfx'|exact hc|now symmetry|exact hfw|exact hbod].
Qed.

(* ========================================================================== *)
(** * The two cases, with the induction hypothesis taken as data              *)
(* ========================================================================== *)

(** The fixpoint context of the right-hand mfixpoint is well formed: the rule
    carries the body judgements at [mfix'], and [nth_error] makes [mfix']
    non-empty.  Same argument as in Conversion/PCUICAlgoConvCtx.v. *)
Lemma wf_local_fix_context_of_body {Γ mfix idx d} :
  nth_error mfix idx = Some d ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  wf_local Σ (Γ ,,, fix_context mfix).
Proof using Type.
  intros hnth hb.
  pose proof (hd := nth_error_all hnth hb).
  unfold on_def_body in hd. destruct hd as [_ (sx & hs & _)].
  exact (typing_wf_local hs).
Qed.

(** The [cn_Fix] case of (O5), NON-CIRCULARLY: the premises are those of the
    rule and the symmetric sub-comparisons arrive as [fix_swap_data].  This is
    the form to call from inside the mutual induction of
    PCUICAlgoConvSym.v. *)
Lemma cn_Fix_sym {Γ mfix mfix' idx decl} :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
  fix_swap_data Γ mfix mfix' ->
  ∑ B s, (Σ ;;; Γ ⊢ tFix mfix' idx ~N[Conv] tFix mfix idx ▹ B)
         × (Σ ;;; Γ ⊢ decl.(dtype) ≤A[Conv] B : tSort s).
Proof using wfΣ gaps hO3A hO4 hDCR.
  intros hnth wfΓ hg hg' hty hbod hty' hbod' hwf hwf' hdata.
  destruct (All2_nth_error_Some _ _ hdata hnth) as (d' & hnth' & (s & hfw & _)).
  assert (wfx' : wf_local Σ (Γ ,,, fix_context mfix'))
    by exact (wf_local_fix_context_of_body hnth' hbod').
  exists d'.(dtype), s. split; [|exact hfw].
  eapply cn_Fix;
    [exact hnth'|exact wfΓ|exact hg'|exact hg|exact hty'|exact hbod'
    |exact hty|exact hbod|exact hwf'|exact hwf|].
  eapply cumul_mfixpoint_swap; [exact wfΓ|exact wfx'|exact hdata].
Qed.

(** The [cn_CoFix] case, same shape with [cofix_guard] and [wf_cofixpoint].
    [fix_swap_data] is reused verbatim: [cumul_mfixpoint] does not know which
    of the two rules it came from. *)
Lemma cn_CoFix_sym {Γ mfix mfix' idx decl} :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
  fix_swap_data Γ mfix mfix' ->
  ∑ B s, (Σ ;;; Γ ⊢ tCoFix mfix' idx ~N[Conv] tCoFix mfix idx ▹ B)
         × (Σ ;;; Γ ⊢ decl.(dtype) ≤A[Conv] B : tSort s).
Proof using wfΣ gaps hO3A hO4 hDCR.
  intros hnth wfΓ hg hg' hty hbod hty' hbod' hwf hwf' hdata.
  destruct (All2_nth_error_Some _ _ hdata hnth) as (d' & hnth' & (s & hfw & _)).
  assert (wfx' : wf_local Σ (Γ ,,, fix_context mfix'))
    by exact (wf_local_fix_context_of_body hnth' hbod').
  exists d'.(dtype), s. split; [|exact hfw].
  eapply cn_CoFix;
    [exact hnth'|exact wfΓ|exact hg'|exact hg|exact hty'|exact hbod'
    |exact hty|exact hbod|exact hwf'|exact hwf|].
  eapply cumul_mfixpoint_swap; [exact wfΓ|exact wfx'|exact hdata].
Qed.

End FixSymmetry.
