(* Distributed under the terms of the MIT license. *)
(** Inject neutral comparison at product types by function eta. Recursion uses
   a normalization-based measure on the type, generalized over renamings so
   the fresh argument's reflexivity is part of the same recursion. Longer
   notes: [proof-commentary-legacy.md#pcuicalgoconveta]. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICSize PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICGlobalEnv PCUICValidity
     PCUICWfUniverses PCUICSN.
(** [PCUICNormal] first: both it and [PCUICNormalLegacy] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICNormalLegacy
     PCUICAlgoConv PCUICAlgoConvProps PCUICWhnfProgress PCUICTypeShape
     PCUICWhnfTypeShape PCUICAlgoConvRename PCUICCumulTyping PCUICAlgoConvType
     PCUICRecordEta
     PCUICNoBlock
     PCUICSigmaCalculus PCUICWeakeningTyp PCUICSortRelevance
     PCUICValidityFull PCUICAlgoConvSound
     PCUICOpenStatements PCUICSoundnessOf
     PCUICValidityProj PCUICWhredSR
     PCUICIndSpine.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Strong induction on a natural number, into [Type].  The inner induction of
    the recursion below; [lt_wf_rect] of the standard library is the same
    thing, written out here so that nothing has to be imported for it. *)
Lemma nat_strong_rect (P : nat -> Type) :
  (forall n, (forall m, m < n -> P m) -> P n) -> forall n, P n.
Proof.
  intros H.
  assert (aux : forall n m, m <= n -> P m).
  { induction n as [|n IH]; intros m hm.
    - apply H. intros k hk. exfalso. lia.
    - apply H. intros k hk. apply IH. lia. }
  intro n. exact (aux n n (Nat.le_refl n)).
Qed.

(** Three facts about reading a list one element longer.  Written out rather
    than assembled from [nth_error_app_ge] and [nth_error_app_lt] so that no
    side condition arrives in an order that depends on the rewrite. *)
Lemma nth_error_snoc_eq {A} (l : list A) (x : A) :
  nth_error (l ++ [x]) #|l| = Some x.
Proof. induction l as [|y l ih]; [reflexivity|exact ih]. Qed.

Lemma nth_error_snoc_gt {A} (l : list A) (x : A) n :
  #|l| < n -> nth_error (l ++ [x]) n = None.
Proof.
  revert n. induction l as [|y l ih]; intros n h.
  - destruct n as [|n]; [cbn in h; lia|now destruct n].
  - destruct n as [|n]; [cbn in h; lia|]. apply ih. cbn in h. lia.
Qed.

Lemma nth_error_snoc_lt {A} (l : list A) (x : A) n y :
  nth_error l n = Some y -> nth_error (l ++ [x]) n = Some y.
Proof.
  revert n. induction l as [|z l ih]; intros n h.
  - destruct n; discriminate.
  - destruct n as [|n]; [exact h|]. now apply ih.
Qed.

Section EtaNeutral.
Context {cf : checker_flags} {no : normalizing_flags}
        {Σ : global_env_ext} {wfΣ : wf Σ} {normΣ : NormalizationIn Σ}.

(** (O2). *)
Context (hO2 : @Whred1CumulSpecStatement cf).

(** The twelve obligations [cumulSpec0_typing] of PCUICCumulTyping.v rests
    on, and (O2)'s three gaps other than validity. *)
Context (gaps : CumulTypingStatement Σ).
Context (hTestMove : IrrelevantTestMoveStatement Σ).

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/Legacy/PCUICAlgoConvSound.v. *)
Context (hBeta : beta_obligation Σ)
        (hIotaIdx : iota_irrel_indices_independent Σ).

(** The deep-layer hypotheses the irrelevant match brings: the test has to be
    consistent (which separates [wh_iota_irrel] from [whne_tCase_irrel]), it
    has to imply the declarative conversion (which is what maps the step onto
    [cumul_iota_irrel] and onto [red_iota_irrel]), and its guard has to move
    along a context change and along a renaming. *)
Context (hTest : IrrelevantCaseTestConsistent Σ)
        (hDeepSound : DeepTypeComparisonSound Σ)
        (hDCR : DeepCaseDataRename Σ).

(** [wh_iota] reads relevance off the declaration, so mapping a strategy step
    into [red1] has to rebuild the certificate [red_iota_rel] asks for. *)
Context (hIndRel : ind_relevance_certificate Σ).

(** (O1) at [whred1] is NOT assumed: Conversion/Legacy/PCUICWhredSR.v proves it
    from exactly the four hypotheses just above, so it is derived. *)
Let hSR : whred1_subject_reduction (Σ := Σ) :=
  @whred1_sr_from_named_debt cf Σ wfΣ gaps hBeta hIotaIdx hDeepSound.

(** The five progress residues of Conversion/Legacy/PCUICNoBlock.v, which is what
    weak head normalisation costs.  [WhnfOfStatement] is not assumed: it is
    the conclusion of [red_typed_to_whnf_whnf] there. *)
Context (hProd : no_type_former_at_prod Σ)
        (hInd : no_junk_at_ind Σ)
        (hCase : case_ctor_fires Σ)
        (hCaseIrrel : case_irrel_fires Σ)
        (hProj : proj_ctor_fires Σ)
        (hFix : fix_fires Σ)
        (hFixRel : fix_relevance_defined Σ).

(** Typed weak-head normalization in the form consumed by [cc_red]. *)
Let hWhnfOf : WhnfOfStatement Σ :=
  fun Γ A t => @red_typed_to_whnf_whnf cf no Σ wfΣ normΣ
                 hProd hInd hCase hCaseIrrel hProj hFix hFixRel hSR hDeepSound
                 hIndRel Γ A t.

(** What VALIDITY costs here.  [PCUICValidityFull.validity_global_of] proves
    validity by an induction with [isType] as its predicate, filling all five
    global head cases; the only residue is [telescope_chain_app], one
    application step down a telescope over a rigid codomain, which is
    injectivity of [tProd] for the typed conversion.
    Conversion/PCUICTypeShape.v and PCUICConstructSpine.v park the same fact at
    other codomains, and the sort of a PROJECTION's instantiated type is
    [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope facts
    below and validity. *)

(** Validity's global-head residue, from which [validity_sort] of
    PCUICValidity.v gives a sorting of any type that types something. *)
Let gv : validity_global Σ := @validity_global_of cf Σ wfΣ.

(** Sorting validity for typed terms. *)
Let hValid : ValidSortStatement Σ.
Proof.
  intros Γ t T ht.
  destruct (validity_sort (wfΣ := wfΣ) gv ht) as (s & hs & _).
  exact (s; hs).
Defined.

(** A sort is never of type [sProp]; [no_sort_at_sProp] of
    Conversion/PCUICSortRelevance.v.  It is what kills the proof irrelevance
    branch of [conv_check_tProd_inv], exactly as it does at [cn_App] of (O5). *)
Context (hSort : @no_sort_at_sProp cf Σ).

(** [WhnfTypeShapeStatement] is derived below, once [hArityReach] is in
    scope.  See the note there. *)

(** (O14) at the ALGORITHMIC layer: two types of the same neutral term are
    comparable, algorithmically.  [NeTypeEqStatement] of PCUICAlgoConv.v is
    this statement with [≤S] in place of [≤A]; [ne_type_eq_algo_of] below
    derives this one from that one and [hO8Ty], (O8) at types. *)
Definition NeTypeEqAlgoStatement : Type :=
  forall Γ t A B,
    whne Σ Γ t -> Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t : B ->
    ∑ s, Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s.

Definition ne_type_eq_algo_of
  (hNeTypeEq : @NeTypeEqStatement cf)
  (hO8Ty : forall Γ pb A B s,
      wf_local Σ Γ -> Σ ;;; Γ ⊢ A ≤S[pb] B : tSort s ->
      Σ ;;; Γ ⊢ A ≤A[pb] B : tSort s) : NeTypeEqAlgoStatement.
Proof.
  intros Γ t A B w hA hB.
  destruct (hNeTypeEq Σ Γ t A B wfΣ w hA hB) as (s & h).
  exists s. exact (hO8Ty Γ Conv A B s (typing_wf_local hA) h).
Defined.

Context (hNeTypeEqA : NeTypeEqAlgoStatement).

(** Type conversion moves the fresh argument's reflexive comparison to the
   domain inferred for the neutral head. The dependencies below instantiate
   [PCUICAlgoConvType.conv_type_conv]. *)
Context (hRelUniq : RelSortUniqueStatement Σ).

(** [arity_reach_not_sort] excludes both constructor spines and bare
   cofixpoints from sort types. *)
Context (hArityReach : @arity_reach_not_sort cf Σ).

(** Exclude constructor spines from sort types. *)
Let hConstr : NoCtorAtSortStatement Σ :=
  @no_constructor_at_sort_from_reach cf Σ wfΣ hArityReach.

(** Exclude bare cofixpoints from sort types. *)
Let hCoFixTy : CoFixTyStatement Σ :=
  @no_cofix_at_sort_from_reach cf Σ hArityReach.

(** The four shapes of a weak head normal TYPE, derived here rather than
    assumed.  [whnf_type_shape] of Conversion/Legacy/PCUICWhnfTypeShape.v proves it
    from three narrower statements, two of which reduce to
    [arity_reach_not_sort], which this section already assumes.  So the only
    thing left to assume for it is the LAMBDA residue,
    [no_prod_chain_to_sort]: no chain of [Conv] steps takes a product to a
    sort.  That residue is genuinely open and genuinely smaller than the
    statement it serves. *)
Context (hProdChain : @no_prod_chain_to_sort cf Σ).

Let hShape : @WhnfTypeShapeStatement cf Σ :=
  @whnf_type_shape_of_reach cf Σ wfΣ hArityReach
    (@no_lambda_at_sort_from cf Σ hProdChain).

(** Record-eta dependencies used to instantiate checking-layer soundness. *)
Context (hCtorParams : @ctor_param_telescope cf Σ)
        (hRecordProj : @record_proj_telescope cf Σ)
        (hCtorSpine : record_eta_ctor_spine Σ).


(** (O14) of Conversion/Legacy/PCUICAlgoConv.v, in the consequence form [cd_ne]
    consumes: the type at which a NEUTRAL comparison holds may be replaced by
    any type of its left side.  It is the only thing (O3) needs beyond (O2)
    and (O10). *)
Context (hO14 : @ConvTypeIndependenceStatement cf).

(** Instantiate checking-layer soundness. *)
Let hO3A : AlgoImpliesSpecCheckStatement Σ :=
  @algo_impl_spec_check_of cf Σ wfΣ hBeta hIotaIdx hDeepSound hCtorParams hRecordProj hCtorSpine hO14.

(** Instantiate weak-head comparison soundness. *)
Let hO3D : AlgoImpliesSpecWhnfStatement Σ :=
  @algo_impl_spec_whnf_of cf Σ wfΣ hBeta hIotaIdx hDeepSound hCtorParams hRecordProj hCtorSpine hO14.

(** The [cd_Construct] re-indexing of (O4). *)
Context (hConstructReindex : ConstructReindexStatement Σ).

(** The [cd_CoFix] re-indexing of (O4). *)
Context (hCoFixReindex : CoFixReindexStatement Σ).

(** The [cd_eta_record] residue of (O4). *)
Context (hProjIndices : ProjIndicesStatement Σ).

(** [AlgoTypeConversionAtStatement] of Conversion/Legacy/PCUICOpenStatements.v, at
    this [Σ]. *)
Let hO4 : AlgoTypeConversionAtStatement Σ :=
  fun Γ pb t u A B s d hB hT =>
    @conv_type_conv cf Σ wfΣ hTest gaps hTestMove hSort hRelUniq hArityReach
      hBeta hIotaIdx hCtorParams hRecordProj hCtorSpine hDeepSound hO14
      hConstructReindex hCoFixReindex hProjIndices
      Γ pb t u A B s d hB hT.

(* The recursion measures a type in a base context and compares in a renamed
   context. Codomain descent extends both contexts; domain descent weakens
   only the target by the fresh binder. *)
Lemma rename_shift_step {ρ : nat -> nat} {i k : nat} {x y : term} :
  rename (ρ ∘ rshiftk (S i)) x = rename (rshiftk (S k)) y ->
  rename ((fun j => S (ρ j)) ∘ rshiftk (S i)) x = rename (rshiftk (S (S k))) y.
Proof using Type.
  intro e.
  transitivity (rename S (rename (ρ ∘ rshiftk (S i)) x)).
  - rewrite rename_compose. apply rename_ext. intro j. reflexivity.
  - rewrite e, rename_compose. apply rename_ext. intro j. reflexivity.
Qed.

Lemma ren_change_shift1 {Δ Ξ ρ na T} :
  ren_change (Σ := Σ) Δ Ξ ρ ->
  wf_local Σ (Ξ ,, vass na T) ->
  ren_change (Σ := Σ) Δ (Ξ ,, vass na T) (fun i => S (ρ i)).
Proof using Type.
  intros h w. destruct h as [hr hb]. split.
  - split; [exact w|].
    intros i decl hP e.
    destruct (hr.2 i decl hP e) as (decl' & e' & ean & hty & hbod).
    exists decl'. split; [exact e'|]. split; [exact ean|]. split.
    + exact (rename_shift_step hty).
    + destruct (decl_body decl) as [b|]; [|exact I].
      cbn in hbod |- *.
      destruct (decl_body decl') as [b'|]; cbn in hbod |- *; [|discriminate].
      f_equal. injection hbod as hbod. exact (rename_shift_step hbod).
  - intro i. exact (hb i).
Qed.

(** The identity renaming, which starts the recursion. *)
Lemma ren_change_id {Δ} : wf_local Σ Δ -> ren_change (Σ := Σ) Δ Δ ren_id.
Proof using Type.
  intro w. split.
  - split; [exact w|].
    intros i decl hP e. exists decl. split; [exact e|].
    split; [reflexivity|]. split.
    + apply rename_ext. intro j. reflexivity.
    + destruct (decl_body decl) as [b|]; [|exact I]. cbn.
      f_equal; try (apply rename_ext; intro j; reflexivity).
  - intro i. reflexivity.
Qed.

(** A renaming commutes with an application spine. *)
Lemma rename_mkApps_spine (f : nat -> nat) (t : term) (l : list term) :
  rename f (mkApps t l) = mkApps (rename f t) (map (rename f) l).
Proof using Type.
  revert t. induction l as [|a l ih]; intro t; [reflexivity|].
  cbn. exact (ih (tApp t a)).
Qed.

(** The renaming the DOMAIN recursion uses, read as a lift. *)
Lemma rename_shift1 {ρ : nat -> nat} {x : term} :
  rename (fun i => S (ρ i)) x = lift0 1 (rename ρ x).
Proof using Type.
  rewrite lift_rename. rewrite rename_compose.
  apply rename_ext. intro j. unfold lift_renaming. reflexivity.
Qed.


(* ========================================================================== *)
(** * 1. The two components of the measure                                    *)
(* ========================================================================== *)

(** [cored] is built by EXTENDING a sequence at its far end, so prepending a
    step is an induction and not a constructor. *)
Lemma cored_prepend {Γ t v u} :
  red1 Σ Γ t v -> cored Σ Γ u v -> cored Σ Γ u t.
Proof using Type.
  intros r h. revert t r. induction h as [x y r'|x y z h ih r']; intros t r.
  - eapply cored_trans; [|exact r']. econstructor. exact r.
  - eapply cored_trans; [|exact r']. exact (ih t r).
Qed.

(** A typed reduction sequence either stands still or is a [cored] step. *)
Lemma red_typed_cored {Γ T t u} :
  red_typed typing Σ Γ T t u -> (u = t) + cored Σ Γ u t.
Proof using hDeepSound hIndRel.
  induction 1 as [t ht|t v u ht r _ ih].
  - now left.
  - right. destruct ih as [->|hc].
    + now constructor; apply (whred1_red1 hDeepSound hIndRel).
    + exact (cored_prepend (whred1_red1 hDeepSound hIndRel r) hc).
Qed.

(** A congruence map transports [cored].  This is the whole of "passing to a
    subterm, or under a binder, does not raise the height". *)
Lemma cored_map {Γ Δ} {g : term -> term} :
  (forall x y, red1 Σ Δ x y -> red1 Σ Γ (g x) (g y)) ->
  forall x y, cored Σ Δ y x -> cored Σ Γ (g y) (g x).
Proof using Type.
  intros hg x y h. induction h as [a b r|a b c h ih r].
  - now constructor; apply hg.
  - eapply cored_trans; [exact ih|now apply hg].
Qed.

(* ========================================================================== *)
(** * 2. Typing read off the judgements                                       *)
(* ========================================================================== *)

(** [red_typed_cumulSpec0_conv], [conv_check_subject_typed],
    [conv_ne_subject_typed] and [conv_ne_whnf_subject_typed] live in
    Conversion/Legacy/PCUICAlgoConvProps.v, stated at the AT-form of (O2), because
    Conversion/Legacy/PCUICAlgoConvSound.v needs the last of them at [cn_Proj] and is
    upstream of this file.  They are applied below as
    [... (hO2 Σ wfΣ) ...]. *)

(** Both sides of a comparison AT A SORT are types at that sort.  Free: the
    type index of a [cc_red] does not reduce when it is a sort, and the two
    [red_typed] sequences carry a typing of their source. *)
Lemma conv_check_sort_sides {Γ pb A B S} :
  Σ ;;; Γ ⊢ A ≤A[pb] B : tSort S ->
  (Σ ;;; Γ |- A : tSort S) × (Σ ;;; Γ |- B : tSort S).
Proof using Type.
  intro h. depelim h.
  apply red_typed_tSort in r as ->.
  split; [exact (red_typed_source _ _ _ _ _ _ r0)
         |exact (red_typed_source _ _ _ _ _ _ r1)].
Qed.


(* ========================================================================== *)
(** * 3. Neutrality of an application whose argument is neutral               *)
(* ========================================================================== *)

(** [whne_tApp] is blocked when the head is a FIXPOINT application: such an
    application can be a redex, and the rule refuses it.  With a NEUTRAL
    argument it is not a redex either way, and the four stuck-fixpoint rules
    say so: the new argument either lands past the recursive position, which
    keeps [whne_tFix_short] or [whne_tFix_undef], or lands ON it, and then it
    is itself neutral, which is [whne_tFix_stuck]. *)
Lemma whne_tApp_ne {Γ f a} : whne Σ Γ f -> whne Σ Γ a -> whne Σ Γ (tApp f a).
Proof using Type.
  intros hf ha.
  assert (spine : forall mfix idx args,
             tApp (mkApps (tFix mfix idx) args) a
             = mkApps (tFix mfix idx) (args ++ [a])).
  { intros mfix idx args. now rewrite mkApps_app. }
  destruct hf as [ i e | c ui decl hd hb
                 | f' a' hf' e | mfix idx args e | mfix idx args narg fn e1 e2
                 | mfix idx args narg fn a0 e1 e2 hne0
                 | mfix idx args narg fn a0 e1 e2 hfr0
                 | ci p c brs Tc htc hrelci hc
                 | ci p c brs d nl nr hl hr hne
                 | ci p c mdecl idecl indices hdi hnoc hty hirrci
                 | p c hc ].
  - apply whne_tApp; [now apply whne_tRel|reflexivity].
  - apply whne_tApp; [now eapply whne_tConst|reflexivity].
  - apply whne_tApp; [now apply whne_tApp|].
    unfold isFixApp. rewrite head_tapp. exact e.
  - rewrite spine. now eapply whne_tFix_undef.
  - rewrite spine.
    destruct (Nat.eq_dec narg #|args|) as [->|hnarg].
    + eapply whne_tFix_stuck; [exact e1|apply nth_error_snoc_eq|exact ha].
    + eapply whne_tFix_short; [exact e1|].
      apply nth_error_snoc_gt.
      apply nth_error_None in e2. lia.
  - rewrite spine.
    eapply whne_tFix_stuck;
      [exact e1|now apply nth_error_snoc_lt|exact hne0].
  - rewrite spine.
    eapply whne_tFix_irrel;
      [exact e1|now apply nth_error_snoc_lt|exact hfr0].
  - apply whne_tApp; [|reflexivity]. eapply whne_tCase; eassumption.
  - (* whne_tCase_irrel *)
    apply whne_tApp; [|reflexivity].
    exact (whne_tCase_irrel Σ Γ ci p c brs d nl nr hl hr hne).
  - (* whne_tCase_empty *)
    apply whne_tApp; [|reflexivity].
    exact (whne_tCase_empty Σ Γ ci p c mdecl idecl indices hdi hnoc hty hirrci).
  - apply whne_tApp; [now apply whne_tProj|reflexivity].
Qed.

(** Neutrality, and weak head normality, under one weakening. *)
Lemma whne_lift1 {Γ na A t} :
  wf_local Σ (Γ ,, vass na A) -> whne Σ Γ t -> whne Σ (Γ ,, vass na A) (lift0 1 t).
Proof using wfΣ hDCR.
  intros wf h.
  assert (wΓ : wf_local Σ Γ) by (depelim wf; assumption).
  rewrite lift_rename.
  eapply (whne_rename hDCR (Γ := Γ ,,, []) (Δ := Γ ,,, [vass na A] ,,, lift_context 1 0 []));
    [|exact h].
  exact (weakening_ren_change hDCR (Γ := Γ) (Γ' := [vass na A]) (Δ := []) wΓ wf).
Qed.

(* Compare neutrals at any well-typed expected type by recursion on the
   type's normalization measure and size. Generalization over the target
   renaming includes reflexivity of the fresh eta argument in the recursion. *)
Theorem neutral_conv_check_rec :
  forall (Γ : context) (T : term), Acc (cored Σ Γ) T ->
  forall (n : nat) (Δ : context) (g : term -> term),
    (forall x y, red1 Σ Δ x y -> red1 Σ Γ (g x) (g y)) ->
    forall (A : term) sA, Σ ;;; Δ |- A : tSort sA ->
    g A = T -> size A <= n ->
    forall (Ξ : context) (ρ : nat -> nat), ren_change (Σ := Σ) Δ Ξ ρ ->
    forall pb t u M,
      whne Σ Ξ t -> whne Σ Ξ u ->
      Σ ;;; Ξ |- t : rename ρ A -> Σ ;;; Ξ |- u : rename ρ A ->
      Σ ;;; Ξ ⊢ t ~W[Conv] u ▹ M ->
      Σ ;;; Ξ ⊢ t ≤A[pb] u : rename ρ A.
Proof using hTestMove wfΣ hO2 hWhnfOf hValid hO3A hO4 hSort hShape hNeTypeEqA hDCR hTest hDeepSound.
  intros Γ T hacc.
  induction hacc as [T _ IHacc].
  intro n. induction n as [n IHn] using nat_strong_rect.
  intros Δ g hg A sA hA hgA hsize Ξ ρ hren pb t u M wt wu ht hu hne.
  (* the type, normalised in the BASE context and transported *)
  assert (hAr : Σ ;;; Ξ |- rename ρ A : tSort sA) by exact (ty_ren hren hA).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (hB : Σ ;;; Δ |- B : tSort sA) by exact (red_typed_target _ _ _ _ _ _ rA).
  pose proof (rAr := red_typed_rename hDCR hren rA).
  assert (wBr : whnf Σ Ξ (rename ρ B)) by exact (whnf_rename hDCR hren wB).
  assert (htB : Σ ;;; Ξ |- t : rename ρ B)
    by exact (retype_along_red hO2 rAr _ ht).
  assert (huB : Σ ;;; Ξ |- u : rename ρ B)
    by exact (retype_along_red hO2 rAr _ hu).
  assert (hBr : Σ ;;; Ξ |- rename ρ B : tSort sA) by exact (ty_ren hren hB).
  assert (wfΞ : wf_local Σ Ξ) by exact (typing_wf_local ht).
  assert (hgoal : Σ ;;; Ξ ⊢ t ≤D[pb] u : rename ρ B).
  { destruct (hShape _ _ _ wB hB) as [[(s0 & ->)|(na & A1 & B1 & ->)]
                                     |[(i & univ & args & ->)|wneB]].
    - (* a SORT: [cd_ne_type] *)
      eapply cd_ne_type; [exact htB|exact huB|exact wt|exact wu|exact hne].
    - (* a PRODUCT: ETA, the case this file is for *)
      assert (eP : rename ρ (tProd na A1 B1)
                   = tProd na (rename ρ A1) (rename (shiftn 1 ρ) B1))
        by reflexivity.
      rewrite eP in htB, huB, hBr |- *.
      pose proof (hj := inversion_Prod_binder hBr na (rename ρ A1)
                          (rename (shiftn 1 ρ) B1) eq_refl).
      assert (wfΞ' : wf_local Σ (Ξ ,, vass na (rename ρ A1)))
        by exact (localenv_cons_abs wfΞ hj).
      (* the two components of the product, sorted in the BASE context *)
      destruct (inversion_Prod_binder hB na A1 B1 eq_refl) as (_ & s1 & hA1 & _).
      destruct (inversion_Prod_codom hB) as (s2 & hB1).
      (* the two congruence maps, and the two size drops *)
      assert (hga : forall x y, red1 Σ Δ x y ->
                                red1 Σ Γ (g (tProd na x B1)) (g (tProd na y B1)))
        by (intros x y r; apply hg; now apply prod_red_l).
      assert (hgb : forall x y, red1 Σ (Δ ,, vass na A1) x y ->
                                red1 Σ Γ (g (tProd na A1 x)) (g (tProd na A1 y)))
        by (intros x y r; apply hg; now apply prod_red_r).
      assert (hszA1 : size A1 < size (tProd na A1 B1)) by (cbn; lia).
      assert (hszB1 : size B1 < size (tProd na A1 B1)) by (cbn; lia).
      (* the eta expansions and their typings *)
      assert (hPw : Σ ;;; Ξ ,, vass na (rename ρ A1)
                      |- tProd na (lift0 1 (rename ρ A1))
                           (lift 1 1 (rename (shiftn 1 ρ) B1)) : tSort sA)
        by exact (weakening Σ Ξ [vass na (rename ρ A1)] _ _ wfΣ wfΞ' hBr).
      assert (hrel0 : Σ ;;; Ξ ,, vass na (rename ρ A1)
                        |- tRel 0 : lift0 1 (rename ρ A1))
        by exact (type_Rel Σ _ 0 (vass na (rename ρ A1)) wfΞ' eq_refl).
      assert (wrel0 : whne Σ (Ξ ,, vass na (rename ρ A1)) (tRel 0))
        by (apply whne_tRel; reflexivity).
      assert (happt : Σ ;;; Ξ ,, vass na (rename ρ A1)
                        |- tApp (lift0 1 t) (tRel 0) : rename (shiftn 1 ρ) B1).
      { pose proof (h := type_App Σ (Ξ ,, vass na (rename ρ A1)) (lift0 1 t) na
                           (lift0 1 (rename ρ A1))
                           (lift 1 1 (rename (shiftn 1 ρ) B1)) sA (tRel 0) hPw
                           (weakening Σ Ξ [vass na (rename ρ A1)] _ _ wfΣ wfΞ' htB)
                           hrel0).
        rewrite subst_rel0_lift_id in h. exact h. }
      assert (happu : Σ ;;; Ξ ,, vass na (rename ρ A1)
                        |- tApp (lift0 1 u) (tRel 0) : rename (shiftn 1 ρ) B1).
      { pose proof (h := type_App Σ (Ξ ,, vass na (rename ρ A1)) (lift0 1 u) na
                           (lift0 1 (rename ρ A1))
                           (lift 1 1 (rename (shiftn 1 ρ) B1)) sA (tRel 0) hPw
                           (weakening Σ Ξ [vass na (rename ρ A1)] _ _ wfΣ wfΞ' huB)
                           hrel0).
        rewrite subst_rel0_lift_id in h. exact h. }
      (* REFLEXIVITY AT THE VARIABLE, by the recursion at the DOMAIN.  The
         renaming is what makes this a state of the recursion: the state's type
         is [A1] in the BASE context, and the comparison is wanted at
         [lift0 1 (rename ρ A1)] under the new binder, which is that type
         along the renaming [S ∘ ρ]. *)
      destruct (hValid _ _ _ hrel0) as (sV & hV).
      destruct (hWhnfOf _ _ _ hV) as (V & rV & wV).
      pose proof (hneV := cnw_red typing Σ (Ξ ,, vass na (rename ρ A1)) Conv
                            (tRel 0) (tRel 0) _ V sV
                            (cn_Rel typing Σ (Ξ ,, vass na (rename ρ A1)) Conv 0
                               (lift0 1 (rename ρ A1)) hrel0) hV rV wV).
      assert (e1 : rename (fun i => S (ρ i)) A1 = lift0 1 (rename ρ A1))
        by apply rename_shift1.
      assert (hdomrefl : Σ ;;; Ξ ,, vass na (rename ρ A1)
                           ⊢ tRel 0 ≤A[Conv] tRel 0 : lift0 1 (rename ρ A1)).
      { rewrite <- e1. rewrite <- e1 in hrel0.
        destruct (red_typed_cored rA) as [eAB|hcored].
        - refine (IHn (size A1) _ Δ (fun x => g (tProd na x B1)) hga A1 s1 hA1
                    _ (Nat.le_refl _)
                    _ (fun i => S (ρ i)) (ren_change_shift1 hren wfΞ')
                    Conv (tRel 0) (tRel 0) V wrel0 wrel0 hrel0 hrel0 hneV).
          + rewrite eAB in hszA1. lia.
          + cbn. rewrite <- hgA. now rewrite eAB.
        - refine (IHacc (g (tProd na A1 B1)) _ (size A1) Δ
                    (fun x => g (tProd na x B1)) hga A1 s1 hA1
                    eq_refl (Nat.le_refl _)
                    _ (fun i => S (ρ i)) (ren_change_shift1 hren wfΞ')
                    Conv (tRel 0) (tRel 0) V wrel0 wrel0 hrel0 hrel0 hneV).
          rewrite <- hgA. exact (cored_map hg _ _ hcored). }
      (* the head's inferred type is a PRODUCT, and its domain takes [tRel 0] *)
      assert (htM : Σ ;;; Ξ |- t : M) by exact (conv_ne_whnf_subject_typed (hO2 Σ wfΣ) hne).
      assert (wM : whnf Σ Ξ M) by (depelim hne; assumption).
      destruct (hNeTypeEqA _ _ _ _ wt htB htM) as (sBM & hBM).
      destruct (conv_check_tProd_inv hBM) as (M' & rM & wM' & disj).
      assert (eM : M' = M) by exact (red_typed_at_whnf (hTest := hTest) wM rM).
      subst M'.
      assert (hMprod : ∑ na' A' B',
                 (M = tProd na' A' B')
                 × (Σ ;;; Ξ ,, vass na (rename ρ A1) |- tRel 0 : lift0 1 A')
                 × (Σ ;;; Ξ ,, vass na (rename ρ A1)
                      ⊢ tRel 0 ≤A[Conv] tRel 0 : lift0 1 A')).
      { destruct disj as [[eq|(na' & A' & B' & s1' & s2' & eq & ean & cA & cB & _)]
                         |hirr].
        - exists na, (rename ρ A1), (rename (shiftn 1 ρ) B1).
          split; [exact eq|split; [exact hrel0|exact hdomrefl]].
        - exists na', A', B'. split; [exact eq|].
          pose proof (cAw := weakening_conv_check_0 hDCR
                               (Γ' := [vass na (rename ρ A1)]) wfΞ' cA).
          destruct (conv_check_sort_sides cAw) as (hA1w & hA'w).
          split.
          + eapply type_Cumul; [exact hrel0|exact hA'w|].
            eapply cumul_Sym, cumul_Sym, hO3A. exact cAw.
          + eapply hO4; [exact hdomrefl|exact hA'w|].
            exact cAw.
        - exfalso. eapply sort_not_irrelevant_of_no_sort_at_sProp;
            [exact hSort|exact hirr]. }
      destruct hMprod as (na' & A' & B' & -> & hrel0' & harg).
      (* the neutral comparison, weakened, at that product *)
      pose proof (hnew := weakening_conv_ne_whnf_0 hDCR
                            (Γ' := [vass na (rename ρ A1)]) wfΞ' hne).
      destruct (conv_ne_whnf_type_typed hne) as (sM & hMs).
      assert (hMw : Σ ;;; Ξ ,, vass na (rename ρ A1)
                      |- tProd na' (lift0 1 A') (lift 1 1 B') : tSort sM)
        by exact (weakening Σ Ξ [vass na (rename ρ A1)] _ _ wfΣ wfΞ' hMs).
      (* the two applications are neutral *)
      assert (wappt : whne Σ (Ξ ,, vass na (rename ρ A1))
                        (tApp (lift0 1 t) (tRel 0)))
        by (apply whne_tApp_ne; [now apply whne_lift1|exact wrel0]).
      assert (wappu : whne Σ (Ξ ,, vass na (rename ρ A1))
                        (tApp (lift0 1 u) (tRel 0)))
        by (apply whne_tApp_ne; [now apply whne_lift1|exact wrel0]).
      (* [cn_App] *)
      pose proof (hnapp := cn_App typing Σ (Ξ ,, vass na (rename ρ A1)) Conv
                             (lift0 1 t) (lift0 1 u) (tRel 0) (tRel 0)
                             na' (lift0 1 A') (lift 1 1 B') sM hMw hnew
                             harg wappt wappu).
      assert (happM : Σ ;;; Ξ ,, vass na (rename ρ A1)
                        |- tApp (lift0 1 t) (tRel 0) : (lift 1 1 B') {0 := tRel 0})
        by exact (type_App Σ (Ξ ,, vass na (rename ρ A1)) (lift0 1 t) na'
                    (lift0 1 A') (lift 1 1 B') sM (tRel 0) hMw
                    (weakening Σ Ξ [vass na (rename ρ A1)] _ _ wfΣ wfΞ' htM)
                    hrel0').
      destruct (hValid _ _ _ happM) as (sR & hR).
      destruct (hWhnfOf _ _ _ hR) as (R & rR & wR).
      pose proof (hnwapp := cnw_red typing Σ (Ξ ,, vass na (rename ρ A1)) Conv
                              _ _ _ _ _ hnapp hR rR wR).
      (* RECURSE at the codomain, in the extended context *)
      assert (heta : Σ ;;; Ξ ,, vass na (rename ρ A1)
                       ⊢ tApp (lift0 1 t) (tRel 0)
                       ≤A[Conv] tApp (lift0 1 u) (tRel 0)
                       : rename (shiftn 1 ρ) B1).
      { destruct (red_typed_cored rA) as [eAB|hcored].
        - refine (IHn (size B1) _ (Δ ,, vass na A1) _ hgb B1 s2 hB1 _
                    (Nat.le_refl _) _ (shiftn 1 ρ) (ren_change_vass hren wfΞ')
                    Conv _ _ R wappt wappu happt happu hnwapp).
          + rewrite eAB in hszB1. lia.
          + rewrite <- hgA. now rewrite eAB.
        - refine (IHacc (g (tProd na A1 B1)) _ (size B1) (Δ ,, vass na A1) _ hgb
                    B1 s2 hB1 eq_refl (Nat.le_refl _)
                    _ (shiftn 1 ρ) (ren_change_vass hren wfΞ')
                    Conv _ _ R wappt wappu happt happu hnwapp).
          rewrite <- hgA. exact (cored_map hg _ _ hcored). }
      eapply cd_eta_fun;
        [exact hj|exact htB|exact huB|now apply whnf_ne|now apply whnf_ne
        |exact heta].
    - (* an applied INDUCTIVE: [cd_ne_ind] *)
      assert (eI : rename ρ (mkApps (tInd i univ) args)
                   = mkApps (tInd i univ) (map (rename ρ) args))
        by (rewrite rename_mkApps_spine; reflexivity).
      rewrite eI in htB, huB |- *.
      eapply cd_ne_ind; [exact htB|exact huB|exact wt|exact wu|exact hne].
    - (* a NEUTRAL type: [cd_ne] *)
      eapply cd_ne;
        [exact htB|exact huB|exact (whne_rename hDCR hren wneB)|exact wt|exact wu
        |exact hne]. }
  eapply cc_red;
    [exact hAr|exact rAr|exact wBr
    |apply red_typed_refl; exact htB|now apply whnf_ne
    |apply red_typed_refl; exact huB|now apply whnf_ne|exact hgoal].
Qed.

(* ========================================================================== *)
(** * 5. What the recursion gives                                             *)
(* ========================================================================== *)

(** The statement of [neutral_conv_check] of
    Conversion/Legacy/PCUICAlgoConvComplete.v, proved here without [hProdNe]. *)
Theorem neutral_conv_check_proved {Γ pb t u A M} :
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using hTestMove wfΣ normΣ hO2 hWhnfOf hValid hO3A hO4 hSort hShape hNeTypeEqA hDCR hTest hDeepSound.
  intros wt wu ht hu hne.
  destruct (hValid _ _ _ ht) as (s & hA).
  assert (hid : ren_change (Σ := Σ) Γ Γ ren_id)
    by exact (ren_change_id (typing_wf_local ht)).
  assert (e : rename ren_id A = A) by apply rename_ren_id.
  pose proof (X := neutral_conv_check_rec Γ A (normΣ Γ A (iswelltyped hA))
                     (size A) Γ (fun x => x) (fun x y r => r) A s hA eq_refl
                     (Nat.le_refl _) Γ ren_id hid pb t u M wt wu).
  rewrite e in X. exact (X ht hu hne).
Qed.

(** A weak head normal form does not step, so a CHECKING comparison whose type
    and whose two subjects are already weak head normal forms is a comparison
    at the WHNF layer.  The same reading of [cc_red] as [algo_refl_whnf] of
    PCUICAlgoConvComplete.v. *)
Lemma conv_check_whnf_layer {Γ pb t u A} :
  whnf Σ Γ A -> whnf Σ Γ t -> whnf Σ Γ u ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤D[pb] u : A.
Proof using wfΣ hTest.
  intros wA wt wu h. depelim h.
  rewrite (red_typed_at_whnf (hTest := hTest) wA r) in r0, r1, c.
  rewrite (red_typed_at_whnf (hTest := hTest) wt r0) in c.
  rewrite (red_typed_at_whnf (hTest := hTest) wu r1) in c.
  exact c.
Qed.

(** Product-type neutral comparison used by completeness as [hProdNe]. *)
Theorem neutral_at_prod : @NeutralAtProdStatement cf Σ.
Proof using hTestMove wfΣ normΣ hO2 hWhnfOf hValid hO3A hO4 hSort hShape hNeTypeEqA hDCR hTest hDeepSound.
  intros Γ pb t u na A0 B0 M wt wu ht hu hne.
  apply conv_check_whnf_layer;
    [apply whnf_tProd|now apply whnf_ne|now apply whnf_ne|].
  exact (neutral_conv_check_proved wt wu ht hu hne).
Qed.

(** Specialize neutral eta comparison to reflexivity at a product type. The
   recursion above supplies this case without assuming checking reflexivity. *)
Corollary refl_at_prod_neutral_proved {Γ t na A0 B0 M} :
  whne Σ Γ t -> Σ ;;; Γ |- t : tProd na A0 B0 ->
  Σ ;;; Γ ⊢ t ~W[Conv] t ▹ M ->
  Σ ;;; Γ ⊢ t ≤D[Conv] t : tProd na A0 B0.
Proof using hTestMove wfΣ normΣ hO2 hWhnfOf hValid hO3A hO4 hSort hShape hNeTypeEqA hDCR hTest hDeepSound.
  intros w ht h. exact (neutral_at_prod Γ Conv t t na A0 B0 M w w ht ht h).
Qed.

End EtaNeutral.
