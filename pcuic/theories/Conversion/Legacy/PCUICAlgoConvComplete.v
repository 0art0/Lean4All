(* Distributed under the terms of the MIT license. *)
(** Conditional completeness of legacy algorithmic conversion. Normalize the
   expected type and both subjects, then rebuild each declarative case
   algorithmically. The section hypotheses expose normalization, structural
   transport, and remaining case-specific obligations. Longer notes:
   [proof-commentary-legacy.md#pcuicalgoconvcomplete]. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp PCUICGlobalEnv
     PCUICWfUniverses PCUICSN.
(** [PCUICNormal] first: both it and [PCUICNormalLegacy] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalCaseRelevance.
From MetaRocq.PCUIC Require Import PCUICNormalLegacy PCUICCumulTyping PCUICIotaTyping
     PCUICNoBlock
     PCUICAlgoConv PCUICAlgoConvProps PCUICWhnfProgress PCUICTypeShape PCUICWhnfTypeShape PCUICAlgoConvRename
     PCUICSortRelevance PCUICAlgoConvType PCUICRecordEta PCUICAlgoConvEta
     PCUICSigmaCalculus PCUICWeakeningTyp PCUICValidity
     PCUICValidityFull PCUICAlgoConvSound
     PCUICOpenStatements PCUICSoundnessOf
     PCUICValidityProj PCUICWhredSR
     PCUICIndSpine.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context {cf : checker_flags} {no : normalizing_flags}
        {Σ : global_env_ext} {wfΣ : wf Σ} {normΣ : NormalizationIn Σ}
        {hrel : relevance_exclusive Σ}.

(** The twelve obligations [cumulSpec0_typing] of PCUICCumulTyping.v rests on.
    They are what the section takes instead of [SpecTypedStatement]: that
    statement IS the conclusion of [cumulSpec0_typing], so taking the record
    the theorem needs and applying it is better than restating it. *)
Context (gaps : CumulTypingStatement Σ).
Context (hTestMove : IrrelevantTestMoveStatement Σ).

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/Legacy/PCUICAlgoConvSound.v. *)
Context (hBeta : beta_obligation Σ)
        (hIotaIdx : iota_irrel_indices_independent Σ).

(** The deep-layer hypotheses the irrelevant match brings: consistency of the
    test (which separates [wh_iota_irrel] from [whne_tCase_irrel]), its
    soundness for the declarative conversion, and its transport along a
    context change and along a renaming.  See
    Conversion/Legacy/PCUICNormalLegacy.v. *)
Context (hTest : IrrelevantCaseTestConsistent Σ)
        (hDeepSound : DeepTypeComparisonSound Σ)
        (hDCR : DeepCaseDataRename Σ).

(** (O1) at [whred1] is NOT assumed: Conversion/Legacy/PCUICWhredSR.v proves it from
    exactly the four hypotheses just above, so it is derived.  Assuming it
    instead would make every result below look as though it rested on subject
    reduction in its own right, when it rests on [gaps], [hBeta], [hRelIdx]
    and [hIotaIdx] and on nothing else. *)
Let hSR : whred1_subject_reduction (Σ := Σ) :=
  @whred1_sr_from_named_debt cf Σ wfΣ gaps hBeta hIotaIdx hDeepSound.

(** (O2), which [retype_along_red] consumes to move a term along the type's
    reduction. *)
Context (hO2 : @Whred1CumulSpecStatement cf).

(** The five progress residues of Conversion/Legacy/PCUICNoBlock.v, which is what
    weak head normalisation actually costs.  They are what the section takes
    instead of [WhnfOfStatement]: that statement IS the conclusion of
    [red_typed_to_whnf_whnf] there, and that theorem rests on these five and
    on (O1) at [whred1], which this section already has as [hSR]. *)
Context (hProd : no_type_former_at_prod Σ)
        (hInd : no_junk_at_ind Σ)
        (hCase : case_ctor_fires Σ)
        (hCaseIrrel : case_irrel_fires Σ)
        (hProj : proj_ctor_fires Σ)
        (hFix : fix_fires Σ)
        (hFixRel : fix_relevance_defined Σ).

(** The two directions of the relevance bridge the rules now need: [wh_iota]
    reads relevance off the declaration, so mapping a strategy step into
    [red1] rebuilds the semantic certificate; and [wh_fix] carries the
    operational selector, which completeness has to read off the semantic
    certificate [cumul_fix] carries. *)
Context (hIndRel : ind_relevance_certificate Σ)
        (hFixRelOf : fix_relevance_certificate Σ).

(** Instantiate typed weak-head normalization using
   [PCUICNoBlock.red_typed_to_whnf_whnf]. *)
Let hWhnfOf : WhnfOfStatement Σ :=
  fun Γ A t => @red_typed_to_whnf_whnf cf no Σ wfΣ normΣ
                 hProd hInd hCase hCaseIrrel hProj hFix hFixRel hSR hDeepSound
                 hIndRel Γ A t.

(** Instantiate the typing presuppositions of declarative conversion. *)
Let hSpecTyped : SpecTypedStatement Σ :=
  fun Γ pb t u A h => cumulSpec0_typing Σ wfΣ gaps Γ pb t u A h.

(** What VALIDITY costs here.  [PCUICValidityFull.validity_global_of] proves
    validity by an induction with [isType] as its predicate, filling all five
    global head cases; the only residue is [telescope_chain_app], one
    application step down a telescope over a rigid codomain, which is
    injectivity of [tProd] for the typed conversion.
    Conversion/PCUICTypeShape.v and PCUICConstructSpine.v park the same fact at
    other codomains.  The sort of a PROJECTION's instantiated type, which a
    file that BUILDS a projection comparison at a new universe instance and
    parameter spine has to produce (here [refl_ne_proj] and [complete_Proj]),
    is [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope
    facts below and validity. *)

(** Validity, in the form PCUICValidity.v takes it: the global-head residue
    [validity_global], from which [validity_sort] gives a sorting of any type
    that types something. *)
Let gv : validity_global Σ := @validity_global_of cf Σ wfΣ.

(** Instantiate sorting validity, discarding the additional well-formedness
   witness returned by [validity_sort]. *)
Let hValid : ValidSortStatement Σ.
Proof.
  intros Γ t T ht.
  destruct (validity_sort (wfΣ := wfΣ) gv ht) as (s & hs & _).
  exact (s; hs).
Defined.


(** A sort cannot inhabit [sProp]. [PCUICInjectivity.no_sort_at_sProp_of_inj]
   supplies the downstream instance. *)
Context (hSort : @no_sort_at_sProp cf Σ).

(** Dependencies for algorithmic type conversion, including uniqueness of sort
   relevance across typing derivations. *)
Context (hRelUniq : RelSortUniqueStatement Σ).

(** Exclude a sort reachable from an inductive telescope.
   [PCUICInjectivity.arity_reach_not_sort_of_inj] supplies this fact
   downstream from constructor injectivity. *)
Context (hArityReach : @arity_reach_not_sort cf Σ).

(** Record-eta dependencies used to instantiate checking-layer soundness. *)
Context (hCtorParams : @ctor_param_telescope cf Σ)
        (hRecordProj : @record_proj_telescope cf Σ)
        (hCtorSpine : record_eta_ctor_spine Σ).

(** Projection validity at a new universe instance or parameter spine cannot
   be read directly from the original typing.
   [PCUICRecordEta.validity_proj_of_telescopes] supplies it from the record
   telescope facts. *)
Let hProjSort : @ValidityProjStatement cf Σ :=
  @PCUICRecordEta.validity_proj_of_telescopes cf Σ wfΣ
    (@PCUICIndSpine.ind_spine_inversion cf Σ wfΣ gv)
    hCtorParams hRecordProj.

(** (O14) of Conversion/Legacy/PCUICAlgoConv.v, in the consequence form [cd_ne]
    consumes: the type at which a NEUTRAL comparison holds may be replaced by
    any type of its left side.  It is the only thing (O3) needs beyond (O2)
    and (O10). *)
Context (hO14 : @ConvTypeIndependenceStatement cf).

(** The [cd_Construct] re-indexing of (O4). *)
Context (hConstructReindex : ConstructReindexStatement Σ).

(** The [cd_CoFix] re-indexing of (O4). *)
Context (hCoFixReindex : CoFixReindexStatement Σ).

(** The [cd_eta_record] residue of (O4). *)
Context (hProjIndices : ProjIndicesStatement Σ).

(** Instantiate type-conversion admissibility at the current environment. *)
Let hO4 : AlgoTypeConversionAtStatement Σ :=
  fun Γ pb t u A B s d hB hT =>
    @conv_type_conv cf Σ wfΣ hTest gaps hTestMove hSort hRelUniq hArityReach
      hBeta hIotaIdx hCtorParams hRecordProj hCtorSpine hDeepSound hO14
      hConstructReindex hCoFixReindex hProjIndices
      Γ pb t u A B s d hB hT.

(* Instantiate neutral comparison at products using [PCUICAlgoConvEta].
   Weak-head type classification additionally needs to exclude
   product-to-sort chains, supplied downstream by [PCUICInjectivity]. *)
Context (hProdChain : @no_prod_chain_to_sort cf Σ).

(** Recover the sort comparison at the endpoint of a sort-typing chain.
   [PCUICInjectivity.sort_chain_leq_of_inj] derives this from constructor
   injectivity. *)
Context (hSortChain : @sort_chain_leq cf Σ).

Let hShape : @WhnfTypeShapeStatement cf Σ :=
  @whnf_type_shape_of_reach cf Σ wfΣ hArityReach
    (@no_lambda_at_sort_from cf Σ hProdChain).

(** (O14) at the ALGORITHMIC layer, the statement
    Conversion/Legacy/PCUICAlgoConvEta.v names and derives from (O14) and [hO8Ty]. *)
Context (hNeTypeEqA : @NeTypeEqAlgoStatement cf Σ).

(** Instantiate neutral comparison at products using
   [PCUICAlgoConvEta.neutral_at_prod]. *)
Let hProdNe : NeutralAtProdStatement Σ :=
  @neutral_at_prod cf no Σ wfΣ normΣ hO2 gaps hTestMove hBeta hIotaIdx
    hTest hDeepSound hDCR hIndRel
    hProd hInd hCase hCaseIrrel hProj hFix hFixRel
    hSort hNeTypeEqA hRelUniq hArityReach
    hProdChain hCtorParams hRecordProj hCtorSpine hO14
    hConstructReindex hCoFixReindex hProjIndices.

(** Use [PCUICAlgoConvProps.conv_implies_cumul] to change the comparison mode. *)
Definition hO6 : @ConvImpliesCumulStatement cf := @conv_implies_cumul cf.

(* Checking reflexivity is an explicit hypothesis here. Its
   normalization-based recursion is documented at [AlgoReflStatement]; the
   lemmas below handle individual shapes. *)


Context (hRefl : AlgoReflStatement Σ).

(** If both subjects and the expected type are already weak-head normal,
   uniqueness makes all reductions in [cc_red] reflexive. Thus checking
   reflexivity gives weak-head reflexivity. *)
Lemma algo_refl_whnf {Γ t A} :
  whnf Σ Γ A -> whnf Σ Γ t -> Σ ;;; Γ |- t : A ->
  Σ ;;; Γ ⊢ t ≤D[Conv] t : A.
Proof using wfΣ hrel hRefl hTest hDeepSound hDCR hCaseIrrel.
  intros wA wt ht.
  pose proof (h := hRefl _ _ _ ht). depelim h.
  rewrite (red_typed_at_whnf (hTest := hTest) wA r) in r0, r1, c.
  rewrite (red_typed_at_whnf (hTest := hTest) wt r0) in c.
  rewrite (red_typed_at_whnf (hTest := hTest) wt r1) in c.
  exact c.
Qed.


(* The endpoints of a strategy step share a weak-head normal form. Reduce
   both to that form and use its algorithmic reflexivity. *)

Lemma whred1_algo {Γ t v A s} :
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ |- t : A ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ ⊢ t ≤A[Conv] v : A.
Proof using wfΣ hrel hRefl hSR hO2 hWhnfOf hTest hDeepSound hDCR hCaseIrrel.
  intros hA ht st.
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  assert (hvB : Σ ;;; Γ |- v : B) by exact (hSR _ _ _ _ htB st).
  destruct (hWhnfOf _ _ _ hvB) as (v' & rv & wv).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - exact wB.
  - exact (red_typed_step _ _ _ _ _ _ _ htB st rv).
  - exact wv.
  - exact rv.
  - exact wv.
  - exact (algo_refl_whnf wB wv (red_typed_target _ _ _ _ _ _ rv)).
Qed.

(** Typing is preserved along a whole strategy sequence. *)
Lemma whred_typed {Γ B t v} :
  Σ ;;; Γ |- t : B -> whred (Σ := Σ) Γ t v -> Σ ;;; Γ |- v : B.
Proof using hSR.
  intros ht st. induction st as [t0|t0 w v0 s1 st0 ih] in ht |- *; [exact ht|].
  exact (ih (hSR _ _ _ _ ht s1)).
Qed.

(** A strategy sequence prefixes a [red_typed] sequence. *)
Lemma whred_red_typed {Γ B u} : forall t v,
  Σ ;;; Γ |- t : B -> whred (Σ := Σ) Γ t v ->
  red_typed typing Σ Γ B v u -> red_typed typing Σ Γ B t u.
Proof using hSR.
  intros t v ht st. induction st as [t0|t0 w v0 s1 st0 ih] in ht |- *;
    intro r; [exact r|].
  exact (red_typed_step _ _ _ _ _ _ _ ht s1 (ih (hSR _ _ _ _ ht s1) r)).
Qed.

(** The same as [whred1_algo] at a sequence of steps.  Not a corollary of
    transitivity: the proof is again that the two ends share a weak head
    normal form, so it holds before transitivity is available. *)
Lemma whred_algo {Γ t v A s} :
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ |- t : A ->
  whred (Σ := Σ) Γ t v ->
  Σ ;;; Γ ⊢ t ≤A[Conv] v : A.
Proof using wfΣ hrel hRefl hSR hO2 hWhnfOf hTest hDeepSound hDCR hCaseIrrel.
  intros hA ht st.
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  destruct (hWhnfOf _ _ _ (whred_typed htB st)) as (v' & rv & wv).
  eapply cc_red;
    [exact hA|exact rA|exact wB
    |exact (whred_red_typed _ _ htB st rv)|exact wv|exact rv|exact wv|].
  exact (algo_refl_whnf wB wv (red_typed_target _ _ _ _ _ _ rv)).
Qed.

(* Lift a strategy step through an application spine. This handles the extra
   arguments allowed by declarative fixpoint unfolding. *)
Lemma whred1_mkApps {Γ f f'} l :
  Σ ;;; Γ |- f ⇝w f' -> Σ ;;; Γ |- mkApps f l ⇝w mkApps f' l.
Proof using Type.
  induction l as [|a l ih] in f, f' |- *; intro h; [exact h|].
  cbn. apply ih. now apply wh_app.
Qed.

(** Splitting a list at a position given by [nth_error]. *)
Lemma nth_error_app_split {A} {l : list A} {n a} :
  nth_error l n = Some a -> ∑ l1 l2, (l = l1 ++ a :: l2) × #|l1| = n.
Proof using Type.
  induction l as [|x l ih] in n |- *; intro h; [now destruct n|].
  destruct n as [|n]; cbn in h.
  - noconf h. exists [], l. split; reflexivity.
  - destruct (ih _ h) as (l1 & l2 & e & hl). exists (x :: l1), l2.
    split; [cbn; now rewrite e|cbn; now rewrite hl].
Qed.

(** [cumul_rel].  The specification names the declaration, the strategy reads
    its body off with [option_map]. *)
Lemma rel_whred1 {Γ i body decl} :
  nth_error Γ i = Some decl -> decl_body decl = Some body ->
  Σ ;;; Γ |- tRel i ⇝w lift0 (S i) body.
Proof using Type.
  intros e eb. apply wh_rel. rewrite e. cbn. now rewrite eb.
Qed.

(** [cumul_fix].  [wh_fix] is stated at [tApp (mkApps (tFix mfix idx) args) a]
    with [#|args| = narg], so that it does not overlap [wh_app]; the
    specification rule is stated at [mkApps (tFix mfix idx) args] with
    [is_constructor narg args], which only says the spine reaches the
    recursive argument.  The extra arguments are put back on with
    [whred1_mkApps]. *)
Lemma fix_whred1 {Γ mfix idx args narg fn arg Targ T} :
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg args = true ->
  nth_error args narg = Some arg ->
  Σ ;;; Γ |- arg : Targ -> is_relevant typing Σ Γ Targ ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args ⇝w mkApps fn args.
Proof using hFixRelOf.
  intros hT hu hc he ha hr.
  pose proof (hfr := hFixRelOf Γ mfix idx args narg fn arg Targ T hT hu he ha hr).
  assert (hct : isConstruct_app arg = true)
    by (unfold is_constructor in hc; now rewrite he in hc).
  destruct (nth_error_app_split he) as (l1 & l2 & e & hl1).
  subst args.
  replace (l1 ++ arg :: l2) with ((l1 ++ [arg]) ++ l2)
    by (rewrite <- app_assoc; reflexivity).
  rewrite !(mkApps_app _ (l1 ++ [arg]) l2).
  apply whred1_mkApps.
  rewrite (mkApps_app (tFix mfix idx) l1 [arg]). cbn [mkApps].
  eapply wh_fix; [exact hu|exact hl1|exact hfr|exact hct|exact ha|exact hr].
Qed.

(* A declarative reduction rule that is a strategy step is handled by
   normalization and reduction absorption. Bare inductive heads at product
   arities additionally require comparison through their telescope. *)
Lemma complete_step {Γ pb t v A} :
  Σ ;;; Γ ⊢ t ≤S[pb] v : A ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ ⊢ t ≤A[pb] v : A.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hs st.
  destruct (hSpecTyped _ _ _ _ _ hs) as [ht _].
  destruct (hValid _ _ _ ht) as (s & hA).
  destruct pb; [exact (whred1_algo hA ht st)|].
  exact (hO6 Σ Γ t v A (whred1_algo hA ht st)).
Qed.

(** ** 3a. The nine reduction rules *)

(** [cumul_beta], goal 17. *)
Lemma complete_beta {Γ pb na A t a B sB} :
  lift_typing typing Σ Γ (j_vass na A) ->
  Σ ;;; Γ ,, vass na A |- t : B ->
  (* the rule's sort premise, mirrored here so that the (O8) induction can
     pass it straight through *)
  Σ ;;; Γ ,, vass na A |- B : tSort sB ->
  Σ ;;; Γ |- a : A ->
  Σ ;;; Γ ⊢ tApp (tLambda na A t) a ≤A[pb] t {0 := a} : B {0 := a}.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hj ht hB ha.
  apply complete_step; [now eapply cumul_beta|apply wh_beta].
Qed.

(** [cumul_zeta], goal 18. *)
Lemma complete_zeta {Γ pb na A t a B sB} :
  lift_typing typing Σ Γ (j_vdef na a A) ->
  Σ ;;; Γ ,, vdef na a A |- t : B ->
  Σ ;;; Γ ,, vdef na a A |- B : tSort sB ->
  Σ ;;; Γ ⊢ tLetIn na a A t ≤A[pb] t {0 := a} : B {0 := a}.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hj ht hB.
  apply complete_step; [now eapply cumul_zeta|apply wh_zeta].
Qed.

(** [cumul_rel], goal 19. *)
Lemma complete_rel {Γ pb i body decl} :
  wf_local Σ Γ ->
  nth_error Γ i = Some decl ->
  decl_body decl = Some body ->
  Σ ;;; Γ ⊢ tRel i ≤A[pb] lift0 (S i) body : lift0 (S i) (decl_type decl).
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hwf he hb.
  apply complete_step; [now eapply cumul_rel|exact (rel_whred1 he hb)].
Qed.

(** [cumul_iota_rel], goal 20.  The premises of [wh_iota] are a sublist of
    this rule's own. *)
(** The OPERATIONAL relevance selector the case rules now carry, read off the
    SEMANTIC one the declarative rules carry.  The two agree because the
    scrutinee's type is sorted by the inductive's own sort
    ([case_inductive_relevance]), and a type cannot be both relevant and
    irrelevant ([relevance_exclusive]). *)
Lemma case_relevance_of_is_relevant {Γ ci p ps mdecl idecl indices predctx c} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       indices predctx ->
  Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  is_relevant typing Σ Γ
    (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  inductive_relevance Σ ci.(ci_ind) = Some Relevant.
Proof using wfΣ hrel.
  intros hdecl hside hc hir.
  pose proof (hlook := inductive_relevance_declared (wfΣ := wfΣ) hdecl).
  destruct (case_inductive_relevance (wfΣ := wfΣ) idecl.(ind_relevance) hdecl
              (typing_wf_local hc) hside hlook) as (ss & hss & hsr).
  destruct idecl.(ind_relevance) eqn:eir; try rewrite eir in hlook.
  - exact hlook.
  - exfalso. exact (hrel _ _ _ _ hc hc hir (ss; (hss, hsr))).
Qed.

Lemma complete_iota_rel {Γ pb ci mdecl idecl c u args p ps brs br indices} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ |- mkApps (tConstruct ci.(ci_ind) c u) args
           : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  is_relevant typing Σ Γ
           (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                     ptm brs ->
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  Σ ;;; Γ ⊢ tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs
       ≤A[pb] iota_red ci.(ci_npar) p args br
       : mkApps ptm (indices ++ [mkApps (tConstruct ci.(ci_ind) c u) args]).
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  cbn zeta. intros hdecl hty hirrel hret hside hbr hnth hlen.
  apply complete_step.
  - now eapply cumul_iota_rel.
  - eapply wh_iota; [exact hty| | |exact hnth|exact hlen].
    + exact (type_Case _ _ _ _ _ _ _ _ _ _ hdecl hret hty hside hbr).
    + exact (case_relevance_of_is_relevant hdecl hside hty hirrel).
Qed.

(** Lift fixpoint unfolding through the remaining application spine. *)
Lemma complete_fix {Γ pb mfix idx args narg fn arg Targ T} :
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg args = true ->
  nth_error args narg = Some arg ->
  Σ ;;; Γ |- arg : Targ ->
  is_relevant typing Σ Γ Targ ->
  Σ ;;; Γ ⊢ mkApps (tFix mfix idx) args ≤A[pb] mkApps fn args : T.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound
  hDCR hCaseIrrel hFixRelOf.
  intros hty hu hc he ha hr.
  apply complete_step.
  - now eapply cumul_fix.
  - exact (fix_whred1 hty hu hc he ha hr).
Qed.

(** [cumul_cofix_case], goal 23. *)
Lemma complete_cofix_case {Γ pb ip p mfix idx args narg fn brs T} :
  (* the operational selector [wh_cofix_case] now carries: at an irrelevant
     match the cofixpoint is not unfolded, the match itself is what fires *)
  inductive_relevance Σ ip.(ci_ind) = Some Relevant ->
  Σ ;;; Γ |- tCase ip p (mkApps (tCoFix mfix idx) args) brs : T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  Σ ;;; Γ ⊢ tCase ip p (mkApps (tCoFix mfix idx) args) brs
       ≤A[pb] tCase ip p (mkApps fn args) brs : T.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hlook hty hu.
  (* [wh_cofix_case] now records a typing of the scrutinee, as
     [PCUICNormal.dn_cofix_case] does; [type_Case] has it. *)
  destruct (inversion_Case hty)
    as (indices & ps & mdecl & idecl & isdecl & hret & hc & hside & hbrs & _).
  apply complete_step;
    [now eapply cumul_cofix_case|eapply wh_cofix_case; [exact hc|exact hlook|exact hu]].
Qed.

(** [cumul_cofix_proj], goal 24. *)
Lemma complete_cofix_proj {Γ pb p mfix idx args narg fn T} :
  Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix idx) args) : T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  Σ ;;; Γ ⊢ tProj p (mkApps (tCoFix mfix idx) args)
       ≤A[pb] tProj p (mkApps fn args) : T.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hty hu.
  apply complete_step; [now eapply cumul_cofix_proj|now eapply wh_cofix_proj].
Qed.

(** [cumul_delta], goal 25. *)
Lemma complete_delta {Γ pb c decl body u} :
  declared_constant Σ c decl ->
  Σ ;;; Γ |- tConst c u : decl.(cst_type)@[u] ->
  decl.(cst_body) = Some body ->
  Σ ;;; Γ ⊢ tConst c u ≤A[pb] body@[u] : decl.(cst_type)@[u].
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hd hty hb.
  apply complete_step; [now eapply cumul_delta|now eapply wh_delta].
Qed.

(** [cumul_proj], goal 26. *)
Lemma complete_proj {Γ pb p args u arg T} :
  Σ ;;; Γ |- tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) : T ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  Σ ;;; Γ ⊢ tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) ≤A[pb] arg : T.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hty he.
  apply complete_step; [now eapply cumul_proj|now eapply wh_proj].
Qed.


(** The declarative reflexivity case uses the explicit [AlgoReflStatement]
   hypothesis, with comparison-mode transport when needed. *)
Lemma complete_Refl {Γ pb t A} :
  Σ ;;; Γ |- t : A -> Σ ;;; Γ ⊢ t ≤A[pb] t : A.
Proof using hRefl hTest hDeepSound hDCR hCaseIrrel.
  intro ht. destruct pb; [exact (hRefl _ _ _ ht)|].
  exact (hO6 Σ Γ t t A (hRefl _ _ _ ht)).
Qed.

(** [cumul_Cumul], goal 4.  This is (O4) verbatim, which is the whole reason
    (O4) is stated as an admissibility rather than added to the system. *)
Lemma complete_Cumul {Γ pb t u A B s} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
  Σ ;;; Γ |- B : tSort s ->
  Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : B.
Proof using hTestMove hO4. intros h hB hAB. exact (hO4 Γ pb t u A B s h hB hAB). Qed.

(** [cumul_PI], goal 27.  [is_irrelevant] is a typing at a sort, and the sort
    does not move when the type reduces, so the irrelevance transports along
    the type's own reduction and [cd_PI] applies at the normal form. *)
Lemma complete_PI {Γ pb t u A} :
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  is_irrelevant typing Σ Γ A ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ hSR hO2 hWhnfOf.
  intros ht hu hirr.
  destruct hirr as (s & hA & hir).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  assert (huB : Σ ;;; Γ |- u : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hu]).
  destruct (hWhnfOf _ _ _ htB) as (t' & rt & wt).
  destruct (hWhnfOf _ _ _ huB) as (u' & ru & wu).
  eapply cc_red; [exact hA|exact rA|exact wB|exact rt|exact wt|exact ru|exact wu|].
  eapply cd_PI.
  - exact (red_typed_target _ _ _ _ _ _ rt).
  - exact (red_typed_target _ _ _ _ _ _ ru).
  - exists s. exact (red_typed_target _ _ _ _ _ _ rA, hir).
Qed.

(** [cumul_Sort], goal 7.  Everything is already in weak head normal form, so
    [cc_red] is three reflexivities, and [cd_Sort] takes the rule's premises
    with [S] instantiated to the specification's own [Sort.super s']. *)
Lemma complete_Sort {Γ pb s s'} :
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  Σ ;;; Γ ⊢ tSort s ≤A[pb] tSort s' : tSort (Sort.super s').
Proof using wfΣ hSpecTyped.
  intros hwf ws ws' hc.
  destruct (hSpecTyped _ _ _ _ _ (cumul_Sort typing Σ Γ pb s s' hwf ws ws' hc))
    as [hts hts'].
  assert (hS : Σ ;;; Γ |- tSort (Sort.super s')
                        : tSort (Sort.super (Sort.super s')))
    by (apply type_Sort; [exact hwf|now apply wf_sort_super]).
  eapply cc_red.
  - exact hS.
  - apply red_typed_refl. exact hS.
  - exact (whnf_tSort _ _ _).
  - apply red_typed_refl. exact hts.
  - exact (whnf_tSort _ _ _).
  - apply red_typed_refl. exact hts'.
  - exact (whnf_tSort _ _ _).
  - eapply cd_Sort;
      [exact hwf|exact ws|exact ws'|now apply wf_sort_super|exact hc|].
    reflexivity.
Qed.

(** The right domain's sorting and binder relevance reconstruct the mirror
   premise of [cd_Prod]. Use the product's declared sort as the rule's
   expected sort. *)
Lemma complete_Prod {Γ pb na na' a a' b b' s1 s2} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na a s1) ->
  Σ ;;; Γ ⊢ a ≤S[Conv] a' : tSort s1 ->
  Σ ;;; Γ ⊢ a ≤A[Conv] a' : tSort s1 ->
  Σ ;;; Γ ,, vass na a ⊢ b ≤S[pb] b' : tSort s2 ->
  Σ ;;; Γ ,, vass na a ⊢ b ≤A[pb] b' : tSort s2 ->
  Σ ;;; Γ ⊢ tProd na a b ≤A[pb] tProd na' a' b'
       : tSort (Sort.sort_of_product s1 s2).
Proof using wfΣ hSpecTyped.
  intros hna hj hcvS hcvA hbS hbA.
  destruct (hSpecTyped _ _ _ _ _ hcvS) as [ha ha'].
  destruct (hSpecTyped _ _ _ _ _ hbS) as [hb _].
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Prod typing Σ Γ pb na na' a a' b b' s1 s2 hna hj hcvS hbS))
    as [hp hp'].
  assert (ws1 : wf_sort Σ s1) by exact (typing_wf_sort wfΣ ha).
  assert (ws2 : wf_sort Σ s2) by exact (typing_wf_sort wfΣ hb).
  assert (hj' : lift_typing typing Σ Γ (j_vass_s na' a' s1)).
  { destruct hj as (_ & s & _ & e & er). cbn in e. subst s.
    split; [exact tt|]. exists s1. split; [exact ha'|].
    split; [reflexivity|]. cbn in er |- *. now rewrite <- hna. }
  assert (hprod : wf_sort Σ (Sort.sort_of_product s1 s2))
    by (now apply wf_sort_product).
  assert (hS : Σ ;;; Γ |- tSort (Sort.sort_of_product s1 s2)
                        : tSort (Sort.super (Sort.sort_of_product s1 s2)))
    by (apply type_Sort; [exact (typing_wf_local ha)|exact hprod]).
  eapply cc_red.
  - exact hS.
  - apply red_typed_refl. exact hS.
  - exact (whnf_tSort _ _ _).
  - apply red_typed_refl. exact hp.
  - apply whnf_tProd.
  - apply red_typed_refl. exact hp'.
  - apply whnf_tProd.
  - eapply cd_Prod;
      [exact hna|exact hj|exact hj'|exact hprod|exact hprod| |exact hcvA
      |exact hbA].
    reflexivity.
Qed.

(** ** 3c. The two head congruences *)

(** A [red_typed] sequence to a weak head normal form, read as a checking
    comparison at the ambient sort.  This is [whred_algo] for a sequence that
    is already packaged as [red_typed], which is the shape [hWhnfOf] returns;
    both goals below need it to move from the declaration's own type to its
    weak head normal form. *)
Lemma red_typed_to_whnf_algo {Γ A B s} :
  Σ ;;; Γ |- A : tSort s ->
  red_typed typing Σ Γ (tSort s) A B -> whnf Σ Γ B ->
  Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s.
Proof using wfΣ hrel hRefl hTest hDeepSound hDCR hCaseIrrel.
  intros hA rA wB.
  assert (hS : Σ ;;; Γ |- tSort s : tSort (Sort.super s))
    by (apply type_Sort; [exact (typing_wf_local hA)|exact (typing_wf_sort wfΣ hA)]).
  eapply cc_red.
  - exact hS.
  - apply red_typed_refl. exact hS.
  - exact (whnf_tSort _ _ _).
  - exact rA.
  - exact wB.
  - apply red_typed_refl. exact (red_typed_target _ _ _ _ _ _ rA).
  - exact wB.
  - exact (algo_refl_whnf (whnf_tSort _ _ _) wB (red_typed_target _ _ _ _ _ _ rA)).
Qed.

(** Bare constructor conversion uses [cd_Construct] with an empty spine.
   Normalize only its declared type and use that reduction for the reindexing
   premise. *)
Lemma complete_Construct {Γ pb i k u u' mdecl idecl cdecl} :
  wf_local Σ Γ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  Σ ;;; Γ ⊢ tConstruct i k u ≤A[pb] tConstruct i k u'
       : type_of_constructor mdecl cdecl (i, k) u.
Proof using wfΣ hrel hRefl hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hwf hdecl hc hc' hcmp.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Construct typing Σ Γ pb i k u u' mdecl idecl cdecl
                 hwf hdecl hc hc' hcmp))
    as [hty hty'].
  destruct (hValid _ _ _ hty) as (s & hA).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- tConstruct i k u : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hty]).
  assert (htB' : Σ ;;; Γ |- tConstruct i k u' : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hty']).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - exact wB.
  - apply red_typed_refl. exact htB.
  - exact (whnf_tConstruct Σ Γ i k u []).
  - apply red_typed_refl. exact htB'.
  - exact (whnf_tConstruct Σ Γ i k u' []).
  - eapply (cd_Construct _ _ _ _ i k u u' B
              (type_of_constructor mdecl cdecl (i, k) u) s [] []).
    + exact hwf.
    + exact hdecl.
    + exact hc.
    + exact hc'.
    + exact hcmp.
    + constructor.
    + exact (red_typed_target _ _ _ _ _ _ rA).
    + exact (red_typed_to_whnf_algo hA rA wB).
    + exact htB.
    + exact htB'.
Qed.

(** The empty spine handles a bare inductive only when its declared arity is a
   sort. Product arities require eta expansion until enough arguments are
   supplied for [cd_Ind]. *)
Lemma complete_Ind_at_sort {Γ pb i u u' s0 mdecl idecl} :
  idecl.(ind_type) = tSort s0 ->
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  Σ ;;; Γ ⊢ tInd i u ≤A[pb] tInd i u' : idecl.(ind_type)@[u].
Proof using wfΣ hSpecTyped hValid.
  intros har hwf hdecl hc hc' hcmp.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Ind typing Σ Γ pb i u u' mdecl idecl hwf hdecl hc hc' hcmp))
    as [hty hty'].
  destruct (hValid _ _ _ hty) as (S & hA).
  assert (ws : wf_sort Σ s0@[u]).
  { revert hA. rewrite har. cbn [subst_instance subst_instance_constr].
    intro h. exact (inversion_Sort_wf h). }
  assert (hS : Σ ;;; Γ |- idecl.(ind_type)@[u] : tSort (Sort.super s0@[u])).
  { rewrite har. cbn [subst_instance subst_instance_constr].
    exact (type_Sort Σ Γ s0@[u] hwf ws). }
  assert (ew : whnf Σ Γ (idecl.(ind_type)@[u]))
    by (rewrite har; exact (whnf_tSort _ _ _)).
  eapply cc_red.
  - exact hS.
  - apply red_typed_refl. exact hS.
  - exact ew.
  - apply red_typed_refl. exact hty.
  - exact (whnf_tInd Σ Γ i u []).
  - apply red_typed_refl. exact hty'.
  - exact (whnf_tInd Σ Γ i u' []).
  - revert hty hty'. rewrite har.
    cbn [subst_instance subst_instance_constr]. intros hty hty'.
    eapply (cd_Ind _ _ _ _ i u u' s0@[u] s0@[u] [] []).
    + exact hwf.
    + exact hdecl.
    + exact hc.
    + exact hc'.
    + exact hcmp.
    + rewrite har. cbn [subst_instance subst_instance_constr]. constructor.
    + exact ws.
    + exact ws.
    + reflexivity.
    + exact hty.
    + exact hty'.
Qed.

(** Prepend one reduction step on each side of a checking derivation. Retype
   the sources along its type reduction; the existing derivation already
   provides typings for the reducts. *)
Lemma cc_red_prepend {Γ pb t t1 u u1 A} :
  Σ ;;; Γ |- t ⇝w t1 -> Σ ;;; Γ |- u ⇝w u1 ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t1 ≤A[pb] u1 : A -> Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ hO2.
  intros st su ht hu h.
  depelim h.
  (* [h]'s own data, under the names [depelim] gives it: [t1] types the type,
     [r] reduces it to the normal form [B], and [r0] and [r1] reduce the two
     REDUCTS to their normal forms.  Only those two move. *)
  eapply cc_red; [exact t1|exact r|exact w| |exact w0| |exact w1|exact c].
  - eapply red_typed_step;
      [eapply (retype_along_red hO2); [exact r|exact ht]|exact st|exact r0].
  - eapply red_typed_step;
      [eapply (retype_along_red hO2); [exact r|exact hu]|exact su|exact r1].
Qed.

(** An eta expansion is a BETA REDEX, and the previous identity says the redex
    contracts back to the term that was expanded. *)
Lemma eta_beta_step {Γ na ty M} :
  Σ ;;; Γ |- tApp (lift0 1 (tLambda na ty M)) (tRel 0) ⇝w M.
Proof using Type.
  pose proof (h := wh_beta Σ Γ na (lift0 1 ty) (lift 1 1 M) (tRel 0)).
  rewrite subst_rel0_lift_id in h. exact h.
Qed.

(** Compare lambdas by function eta. Each eta-expanded side beta-reduces to
   the body comparison supplied by induction; [cc_red_prepend] adds those two
   steps. *)
Lemma complete_Lambda {Γ pb na na' ty ty' codom s s2 t t'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na ty s) ->
  Σ ;;; Γ ⊢ ty ≤S[Conv] ty' : tSort s ->
  Σ ;;; Γ ⊢ ty ≤A[Conv] ty' : tSort s ->
  Σ ;;; Γ ,, vass na ty |- codom : tSort s2 ->
  Σ ;;; Γ ,, vass na ty ⊢ t ≤S[Conv] t' : codom ->
  Σ ;;; Γ ,, vass na ty ⊢ t ≤A[Conv] t' : codom ->
  Σ ;;; Γ ⊢ tLambda na ty t ≤A[pb] tLambda na' ty' t' : tProd na ty codom.
Proof using wfΣ hO2 hSpecTyped.
  intros hna hj htyS htyA hcod htS htA.
  destruct (hSpecTyped _ _ _ _ _ htS) as [htt htt'].
  pose proof (wfΓ' := typing_wf_local htt).
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Lambda typing Σ Γ pb na na' ty ty' codom s s2 t t'
                 hna hj htyS hcod htS)) as [hL hL'].
  (* The product's sort is [hcod]'s and [hj]'s, which the rule now carries, so
     this is [type_Prod] rather than validity. *)
  pose (sp := Sort.sort_of_product s s2).
  pose proof (hP := type_Prod Σ Γ na ty codom s s2 hj hcod).
  (* The two eta expansions, typed at the codomain.  Both go through the SAME
     weakened product, since both lambdas are typed at [tProd na ty codom]. *)
  assert (hrel0 : Σ ;;; Γ ,, vass na ty |- tRel 0 : lift0 1 ty)
    by exact (type_Rel Σ _ 0 (vass na ty) wfΓ' eq_refl).
  assert (hPw : Σ ;;; Γ ,, vass na ty
                  |- tProd na (lift0 1 ty) (lift 1 1 codom) : tSort sp)
    by exact (weakening Σ Γ [vass na ty] _ _ wfΣ wfΓ' hP).
  assert (happ : Σ ;;; Γ ,, vass na ty
                   |- tApp (lift0 1 (tLambda na ty t)) (tRel 0) : codom).
  { pose proof (h := type_App Σ (Γ ,, vass na ty) (lift0 1 (tLambda na ty t))
                      na (lift0 1 ty) (lift 1 1 codom) sp (tRel 0) hPw
                      (weakening Σ Γ [vass na ty] _ _ wfΣ wfΓ' hL) hrel0).
    rewrite subst_rel0_lift_id in h. exact h. }
  assert (happ' : Σ ;;; Γ ,, vass na ty
                    |- tApp (lift0 1 (tLambda na' ty' t')) (tRel 0) : codom).
  { pose proof (h := type_App Σ (Γ ,, vass na ty) (lift0 1 (tLambda na' ty' t'))
                      na (lift0 1 ty) (lift 1 1 codom) sp (tRel 0) hPw
                      (weakening Σ Γ [vass na ty] _ _ wfΣ wfΓ' hL') hrel0).
    rewrite subst_rel0_lift_id in h. exact h. }
  eapply cc_red.
  - exact hP.
  - apply red_typed_refl. exact hP.
  - apply whnf_tProd.
  - apply red_typed_refl. exact hL.
  - apply whnf_tLambda.
  - apply red_typed_refl. exact hL'.
  - apply whnf_tLambda.
  - eapply cd_eta_fun;
      [exact (lift_sorting_forget_univ hj)|exact hL|exact hL'
      |apply whnf_tLambda|apply whnf_tLambda|].
    eapply cc_red_prepend;
      [apply eta_beta_step|apply eta_beta_step|exact happ|exact happ'|exact htA].
Qed.

(** The endpoints of a strategy step can be compared in either order by
   reducing to their shared normal form. This construction needs no symmetry
   theorem. *)
Lemma whred1_algo_sym {Γ t v A s} :
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ |- t : A ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ ⊢ v ≤A[Conv] t : A.
Proof using wfΣ hrel hRefl hSR hO2 hWhnfOf hTest hDeepSound hDCR hCaseIrrel.
  intros hA ht st.
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  assert (hvB : Σ ;;; Γ |- v : B) by exact (hSR _ _ _ _ htB st).
  destruct (hWhnfOf _ _ _ hvB) as (v' & rv & wv).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - exact wB.
  - exact rv.
  - exact wv.
  - exact (red_typed_step _ _ _ _ _ _ _ htB st rv).
  - exact wv.
  - exact (algo_refl_whnf wB wv (red_typed_target _ _ _ _ _ _ rv)).
Qed.

(** To absorb a step in the expected type, use algorithmic type conversion.
   Directly prepending it may mismatch the sorts indexing the two type
   reductions. *)
Lemma cc_red_type_prepend {Γ pb t u A A1 s} :
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ |- A ⇝w A1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using hTestMove hrel hRefl wfΣ hSR hO2 hO4 hWhnfOf hTest hDeepSound hDCR hCaseIrrel.
  intros hA st h.
  assert (hS : Σ ;;; Γ |- tSort s : tSort (Sort.super s))
    by (apply type_Sort; [exact (typing_wf_local hA)|exact (typing_wf_sort wfΣ hA)]).
  eapply hO4; [exact h|exact hA|].
  exact (whred1_algo_sym hS hA st).
Qed.


(** For let congruence, first zeta-reduce the result type, then both subjects.
   Retype the subjects along the type reduction and apply the substituted
   body comparison. *)
Lemma complete_LetIn (hLetSubst : ConvCheckSubstLetStatement Σ)
  {Γ pb na na' t t' ty ty' codom s s2 u u'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ
    (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
  Σ ;;; Γ ⊢ t ≤S[Conv] t' : ty ->
  Σ ;;; Γ ⊢ t ≤A[Conv] t' : ty ->
  Σ ;;; Γ ⊢ ty ≤S[Conv] ty' : tSort s ->
  Σ ;;; Γ ⊢ ty ≤A[Conv] ty' : tSort s ->
  Σ ;;; Γ ,, vdef na t ty |- codom : tSort s2 ->
  Σ ;;; Γ ,, vdef na t ty ⊢ u ≤S[Conv] u' : codom ->
  Σ ;;; Γ ,, vdef na t ty ⊢ u ≤A[Conv] u' : codom ->
  Σ ;;; Γ ⊢ tLetIn na t ty u ≤A[pb] tLetIn na' t' ty' u' : tLetIn na t ty codom.
Proof using hTestMove hrel hRefl wfΣ hSR hO2 hO4 hWhnfOf hSpecTyped hTest hDeepSound hDCR hCaseIrrel.
  intros hna hj htS htA htyS htyA hcod huS huA.
  destruct (hSpecTyped _ _ _ _ _ htS) as [htt htt'].
  destruct (hSpecTyped _ _ _ _ _ huS) as [huu huu'].
  destruct (hSpecTyped _ _ _ _ _
              (cumul_LetIn typing Σ Γ pb na na' t t' ty ty' codom s s2 u u'
                 hna hj htS htyS hcod huS)) as [hLet hLet'].
  (* The [tLetIn] type's sort is [hcod]'s, which the rule now carries, so this
     is [type_LetIn_sort] rather than validity. *)
  pose (sl := s2).
  pose proof (hT := type_LetIn_sort (lift_sorting_forget_univ hj) hcod).
  pose proof (hzeta := wh_zeta Σ Γ na t ty codom).
  assert (rr : red_typed typing Σ Γ (tSort sl)
                 (tLetIn na t ty codom) (codom {0 := t}))
    by exact (red_typed_step _ _ _ _ _ _ _ hT hzeta
                (red_typed_refl _ _ _ _ _ (hSR _ _ _ _ hT hzeta))).
  assert (hLetc : Σ ;;; Γ |- tLetIn na t ty u : codom {0 := t})
    by (eapply (retype_along_red hO2); [exact rr|exact hLet]).
  assert (hLetc' : Σ ;;; Γ |- tLetIn na' t' ty' u' : codom {0 := t})
    by (eapply (retype_along_red hO2); [exact rr|exact hLet']).
  eapply (cc_red_type_prepend hT hzeta).
  eapply cc_red_prepend;
    [apply wh_zeta|apply wh_zeta|exact hLetc|exact hLetc'|].
  destruct pb.
  - exact (hLetSubst Γ na t t' ty codom u u' htt htt' huu huu' htA huA).
  - exact (hO6 Σ Γ _ _ _
             (hLetSubst Γ na t t' ty codom u u' htt htt' huu huu' htA huA)).
Qed.

(* Checking transitivity reduces to weak-head transitivity by uniqueness of
   the normalized type and middle term. The lambda-reflexivity lemma below
   instead uses one recursive body comparison after eta expansion and beta
   reduction. *)
Lemma refl_eta_lambda {Γ na A0 B0 na' ty b} :
  Σ ;;; Γ |- tLambda na' ty b : tProd na A0 B0 ->
  Σ ;;; Γ ⊢ tLambda na' ty b ≤D[Conv] tLambda na' ty b : tProd na A0 B0.
Proof using wfΣ hrel hRefl hSR hO2 hValid hTest hDeepSound hDCR hCaseIrrel.
  intro hL.
  destruct (hValid _ _ _ hL) as (sp & hP).
  pose proof (hj := inversion_Prod_binder hP na A0 B0 eq_refl).
  pose proof (wfΓ := typing_wf_local hL).
  assert (wfΓ' : wf_local Σ (Γ ,, vass na A0))
    by exact (localenv_cons_abs wfΓ hj).
  assert (hrel0 : Σ ;;; Γ ,, vass na A0 |- tRel 0 : lift0 1 A0)
    by exact (type_Rel Σ _ 0 (vass na A0) wfΓ' eq_refl).
  assert (hPw : Σ ;;; Γ ,, vass na A0
                  |- tProd na (lift0 1 A0) (lift 1 1 B0) : tSort sp)
    by exact (weakening Σ Γ [vass na A0] _ _ wfΣ wfΓ' hP).
  assert (happ : Σ ;;; Γ ,, vass na A0
                   |- tApp (lift0 1 (tLambda na' ty b)) (tRel 0) : B0).
  { pose proof (h := type_App Σ (Γ ,, vass na A0) (lift0 1 (tLambda na' ty b))
                      na (lift0 1 A0) (lift 1 1 B0) sp (tRel 0) hPw
                      (weakening Σ Γ [vass na A0] _ _ wfΣ wfΓ' hL) hrel0).
    rewrite subst_rel0_lift_id in h. exact h. }
  assert (hb : Σ ;;; Γ ,, vass na A0 |- b : B0)
    by exact (hSR _ _ _ _ happ eta_beta_step).
  eapply cd_eta_fun;
    [exact hj|exact hL|exact hL|apply whnf_tLambda|apply whnf_tLambda|].
  eapply cc_red_prepend;
    [apply eta_beta_step|apply eta_beta_step|exact happ|exact happ|].
  exact (hRefl _ _ _ hb).
Qed.

(** Neutral reflexivity at a product type follows from neutral eta comparison.
   The full product-type case also includes partially applied inductive,
   constructor, and cofixpoint spines, which are not neutral. *)
Lemma refl_at_prod_neutral {Γ t na A0 B0 M} :
  whne Σ Γ t -> Σ ;;; Γ |- t : tProd na A0 B0 ->
  Σ ;;; Γ ⊢ t ~W[Conv] t ▹ M ->
  Σ ;;; Γ ⊢ t ≤D[Conv] t : tProd na A0 B0.
Proof using hProdNe.
  intros w ht h. exact (hProdNe Γ Conv t t na A0 B0 M w w ht ht h).
Qed.

(** The [cd_Sort] branch of reflexivity.  The type index is a sort because the
    case analysis on the type's weak head normal form put us here, so what is
    left is the four side conditions of [cd_Sort] and its two universe
    comparisons.

    [compare_sort Σ Conv s0 s0] is reflexivity of the sort comparison and free.
    The bound [compare_sort Σ Conv (Sort.super s0) S] is exactly [hSortChain],
    applied to the chain [typing_sort_type] reads off the typing derivation.
    The three [wf_sort]s come from [typing_wf_universes], which gives them for
    both the subject and its type at once. *)
Lemma refl_at_sort {Γ s0 S} :
  Σ ;;; Γ |- tSort s0 : tSort S ->
  Σ ;;; Γ ⊢ tSort s0 ≤D[Conv] tSort s0 : tSort S.
Proof using wfΣ hSortChain.
  intro h.
  pose proof (ws0 := typing_sort_wf h s0 eq_refl).
  apply cd_Sort.
  - exact (typing_wf_local h).
  - exact ws0.
  - exact ws0.
  - exact (typing_wf_sort wfΣ h).
  - apply compare_sort_refl.
  - exact (hSortChain Γ (Sort.super s0) S (typing_sort_type h s0 eq_refl)).
Qed.

(** Both sort-indexed branches at the CHECKING layer, which is where
    [AlgoReflStatement] is stated, through one [cc_red] wrapper.

    The reduction of the type is an INPUT, since it is the case analysis of the
    eventual reflexivity theorem that produces it; the subject does not reduce
    at all, being a weak head normal form already.  What the wrapper adds is
    that nothing else is needed: [retype_along_red] moves the subject's typing
    along the type's reduction, and the branch lemma then applies at the
    reduced type. *)
Lemma refl_check_of_whnf {Γ t A S s} :
  whnf Σ Γ t ->
  Σ ;;; Γ |- A : tSort s ->
  red_typed typing Σ Γ (tSort s) A (tSort S) ->
  Σ ;;; Γ |- t : A ->
  (Σ ;;; Γ |- t : tSort S -> Σ ;;; Γ ⊢ t ≤D[Conv] t : tSort S) ->
  Σ ;;; Γ ⊢ t ≤A[Conv] t : A.
Proof using wfΣ hO2.
  intros w hA rA h k.
  pose proof (h' := retype_along_red hO2 rA _ h).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - apply whnf_tSort.
  - apply red_typed_refl. exact h'.
  - exact w.
  - apply red_typed_refl. exact h'.
  - exact w.
  - exact (k h').
Qed.

(** [cd_Sort] at the checking layer. *)
Lemma refl_at_sort_check {Γ s0 A S s} :
  Σ ;;; Γ |- A : tSort s ->
  red_typed typing Σ Γ (tSort s) A (tSort S) ->
  Σ ;;; Γ |- tSort s0 : A ->
  Σ ;;; Γ ⊢ tSort s0 ≤A[Conv] tSort s0 : A.
Proof using wfΣ hSortChain hO2.
  intros hA rA h.
  eapply refl_check_of_whnf; [apply whnf_tSort|exact hA|exact rA|exact h|].
  intro h'. exact (refl_at_sort h').
Qed.

(** Product reflexivity recurses on the domain and codomain. Typing-chain
   inversion supplies their typings, and [hSortChain] recovers the universe
   bound at the conclusion sort. *)
Lemma refl_at_prod {Γ na a b S} :
  Σ ;;; Γ |- tProd na a b : tSort S ->
  Σ ;;; Γ ⊢ tProd na a b ≤D[Conv] tProd na a b : tSort S.
Proof using wfΣ hSortChain hRefl hTest hDeepSound hDCR hCaseIrrel.
  intro h.
  destruct (prod_type_chain (typing_prod_type h na a b eq_refl))
    as [s1 [s2 [ha [hb ch]]]].
  pose proof (hacopy := ha).
  destruct hacopy as (_ & s1' & hA & es1 & hrel1).
  cbn in hA, es1. subst s1'.
  apply (cd_Prod typing Σ Γ Conv na na a a b b s1 s2 S).
  - reflexivity.
  - exact ha.
  - exact ha.
  - exact (wf_sort_product (typing_wf_sort wfΣ hA) (typing_wf_sort wfΣ hb)).
  - exact (typing_wf_sort wfΣ h).
  - exact (hSortChain Γ (Sort.sort_of_product s1 s2) S ch).
  - exact (hRefl Γ a (tSort s1) hA).
  - exact (hRefl (Γ ,, vass na a) b (tSort s2) hb).
Qed.

(** [cd_Prod] at the checking layer, through the same wrapper. *)
Lemma refl_at_prod_check {Γ na a b A S s} :
  Σ ;;; Γ |- A : tSort s ->
  red_typed typing Σ Γ (tSort s) A (tSort S) ->
  Σ ;;; Γ |- tProd na a b : A ->
  Σ ;;; Γ ⊢ tProd na a b ≤A[Conv] tProd na a b : A.
Proof using wfΣ hSortChain hRefl hO2 hTest hDeepSound hDCR hCaseIrrel.
  intros hA rA h.
  eapply refl_check_of_whnf; [apply whnf_tProd|exact hA|exact rA|exact h|].
  intro h'. exact (refl_at_prod h').
Qed.

(* Fixpoint reflexivity uses recursive comparisons of declaration types and
   bodies, with bodies under the fixpoint context. Neutral eliminations
   additionally need the inferred type related to the type supplied by typing
   inversion. *)
Lemma refl_mfixpoint {Γ mfix} :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix mfix.
Proof using hRefl hTest hDeepSound hDCR hCaseIrrel.
  intros hty hbody.
  eapply All_All2; [exact (All_prod _ _ _ _ hty hbody)|].
  intros d [ht hb].
  destruct ht as (_ & s & hdty & _). cbn in hdty.
  destruct hb as (hdbody & _). cbn in hdbody.
  exists s.
  split; [exact (hRefl Γ d.(dtype) (tSort s) hdty)|].
  split; [exact (hRefl (Γ ,,, fix_context mfix) d.(dbody) _ hdbody)|].
  split; reflexivity.
Qed.

(** [cn_Const].  The rule concludes at [cst_type@[u]], which is [type_Const]'s
    own conclusion, so the chain's endpoint plays no part. *)
Lemma refl_ne_const {Γ c u T} :
  Σ ;;; Γ |- tConst c u : T ->
  ∑ decl, Σ ;;; Γ ⊢ tConst c u ~N[Conv] tConst c u ▹ decl.(cst_type)@[u].
Proof using Type.
  intro h.
  destruct (typing_const_base h c u eq_refl) as [decl [wfΓ [hdecl hcu]]].
  exists decl.
  apply (cn_Const typing Σ Γ Conv c decl u u wfΓ hdecl hcu hcu).
  reflexivity.
Qed.

(** [cn_Fix].  Same shape: [decl.(dtype)] is [type_Fix]'s conclusion. *)
Lemma refl_ne_fix {Γ mfix idx T} :
  Σ ;;; Γ |- tFix mfix idx : T ->
  ∑ decl, Σ ;;; Γ ⊢ tFix mfix idx ~N[Conv] tFix mfix idx ▹ decl.(dtype).
Proof using hRefl hTest hDeepSound hDCR hCaseIrrel.
  intro h.
  destruct (typing_fix_base h mfix idx eq_refl)
    as [decl [wfΓ [hguard [hnth [hty [hbody hwf]]]]]].
  exists decl.
  exact (cn_Fix typing Σ Γ Conv mfix mfix idx decl hnth wfΓ hguard hguard
           hty hbody hty hbody hwf hwf (refl_mfixpoint hty hbody)).
Qed.

(** [cn_CoFix].  The rule is UNREACHABLE, a bare [tCoFix] not being [whne];
    the branch is proved anyway so that the case analysis is total without a
    separate unreachability argument. *)
Lemma refl_ne_cofix {Γ mfix idx T} :
  Σ ;;; Γ |- tCoFix mfix idx : T ->
  ∑ decl, Σ ;;; Γ ⊢ tCoFix mfix idx ~N[Conv] tCoFix mfix idx ▹ decl.(dtype).
Proof using hRefl hTest hDeepSound hDCR hCaseIrrel.
  intro h.
  destruct (typing_cofix_base h mfix idx eq_refl)
    as [decl [wfΓ [hguard [hnth [hty [hbody hwf]]]]]].
  exists decl.
  exact (cn_CoFix typing Σ Γ Conv mfix mfix idx decl hnth wfΓ hguard hguard
           hty hbody hty hbody hwf hwf (refl_mfixpoint hty hbody)).
Qed.

(** The step the other three [cn_*] rules all need: a [~N] derivation exposes
    its inferred type at the [~W] layer.  [conv_ne_subject_typed] of
    Conversion/Legacy/PCUICAlgoConvEta.v types the SUBJECT at the inferred type,
    [hValid] gives that type a sort, and [hWhnfOf] reduces it; [cnw_red] is
    then the rule.  Nothing here is about reflexivity. *)
Lemma ne_to_ne_whnf {Γ pb t u B} :
  Σ ;;; Γ ⊢ t ~N[Conv] u ▹ B -> ∑ M, Σ ;;; Γ ⊢ t ~W[pb] u ▹ M.
Proof using wfΣ hO2 hValid hWhnfOf.
  intro h.
  assert (ht : Σ ;;; Γ |- t : B) by (eapply (conv_ne_subject_typed (hO2 Σ wfΣ)); eassumption).
  destruct (hValid _ _ _ ht) as (s & hB).
  destruct (hWhnfOf Γ (tSort s) B hB) as (M & rB & wM).
  exists M. exact (cnw_red typing Σ Γ pb t u B M s h hB rB wM).
Qed.

(** [cn_Proj], given the neutral recursion.  The scrutinee's inferred type is
    whatever the recursion returns; [NeutralIndTypeStatement] is what turns it
    into the inductive application the rule wants, and [complete_Proj] below
    already takes that statement for (O8)'s own projection case.  So this
    branch costs the recursion and NOTHING that was not already on the bill. *)
Lemma refl_ne_proj (hReflNe : AlgoReflNeStatement Σ)
  (hNeInd : NeutralIndTypeStatement Σ) {Γ p c T} :
  whne Σ Γ c -> Σ ;;; Γ |- tProj p c : T ->
  ∑ B, Σ ;;; Γ ⊢ tProj p c ~N[Conv] tProj p c ▹ B.
Proof using wfΣ hO2 hValid hWhnfOf hProjSort hCtorParams hRecordProj gv.
  intros w h.
  destruct (inversion_Proj h)
    as (ui & mdecl & idecl & cdecl & pdecl & args & hdecl & hc & hlen & _).
  destruct (hReflNe Γ c _ w hc) as [B hne].
  destruct (ne_to_ne_whnf (pb := Conv) hne) as [M hW].
  destruct (hNeInd Γ c c p.(proj_ind) ui args M w w hc hW)
    as (univ' & args' & eM & elen & hcM).
  subst M.
  destruct (hProjSort Γ p c univ' mdecl idecl cdecl pdecl args'
              (typing_wf_local hcM) hdecl hcM (validity_mod gv hcM)
              (eq_trans elen hlen)) as (_ & sp & hsp & _). cbn in hsp.
  eexists.
  exact (cn_Proj typing Σ Γ Conv p c c univ' mdecl idecl cdecl pdecl args' sp
           hdecl (eq_trans elen hlen) hsp hW).
Qed.

(** Invert the algorithmic comparison of the head's inferred type to expose a
   product. Its domain comparison transports argument reflexivity to the
   domain required by [cn_App]. *)
Lemma refl_ne_app (hReflNe : AlgoReflNeStatement Σ) {Γ t a T} :
  whne Σ Γ t -> whne Σ Γ (tApp t a) ->
  Σ ;;; Γ |- tApp t a : T ->
  ∑ B, Σ ;;; Γ ⊢ tApp t a ~N[Conv] tApp t a ▹ B.
Proof using hTestMove wfΣ hO2 hValid hWhnfOf hSort hNeTypeEqA hO4 hRefl hBeta
      hIotaIdx hCtorParams hRecordProj hCtorSpine hO14 gaps
      hTest hDeepSound hDCR hCaseIrrel.
  intros wt wta h.
  destruct (inversion_App h) as (na & A & B0 & ht & ha & hret).
  destruct (hReflNe Γ t _ wt ht) as [C hne].
  assert (hC : Σ ;;; Γ |- t : C) by (eapply (conv_ne_subject_typed (hO2 Σ wfΣ)); eassumption).
  destruct (hNeTypeEqA Γ t (tProd na A B0) C wt ht hC) as [s' hcmp].
  destruct (conv_check_tProd_inv hcmp)
    as (C' & rC & wC' & [[eq1 | (na' & A' & B' & s1 & s2 & eq2 & eba & hdom
                                 & hcod & hsrt)] | hirr]).
  - (* the inferred type IS the product inversion of [tApp] gave *)
    subst C'. eexists. eapply cn_App.
    + exact (red_typed_target _ _ _ _ _ _ rC).
    + eapply cnw_red; [exact hne| |exact rC|exact wC'].
      exact (red_typed_source _ _ _ _ _ _ rC).
    + exact (hRefl Γ a A ha).
    + exact wta.
    + exact wta.
  - (* another product, with the two domains compared *)
    subst C'.
    pose proof (@algo_impl_spec_check_of cf Σ wfΣ hBeta hIotaIdx
                  hDeepSound hCtorParams hRecordProj hCtorSpine hO14) as hO3A.
    assert (hA' : Σ ;;; Γ |- A' : tSort s1)
      by exact (snd (hSpecTyped Γ Conv A A' (tSort s1)
                       (hO3A Γ Conv A A' (tSort s1) hdom))).
    eexists. eapply cn_App.
    + exact (red_typed_target _ _ _ _ _ _ rC).
    + eapply cnw_red; [exact hne| |exact rC|exact wC'].
      exact (red_typed_source _ _ _ _ _ _ rC).
    + eapply hO4; [exact (hRefl Γ a A ha)|exact hA'|].
      exact hdom.
    + exact wta.
    + exact wta.
  - (* the [cd_PI] escape: the index is a sort, and a sort is not irrelevant *)
    exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s' hirr).
Qed.


(** Derive weak-head type classification from exclusions for constructors,
   lambdas, and cofixpoints. Product-chain and inductive-telescope
   no-confusion provide these; primitives have no typing rule. *)
Definition whnf_type_shape_of
  (hCtor : @no_ctor_spine_type_at_sort cf Σ)
  (hLam : @no_lambda_at_sort cf Σ)
  (hCoFix : @no_cofix_spine_at_sort cf Σ) : WhnfTypeShapeStatement Σ
  := @whnf_type_shape cf Σ wfΣ hCtor hLam hCoFix.

(** Two neutrals with a neutral comparison are comparable at ANY well formed
    type.  Three of the four shapes are one of the algorithm's own rules; the
    fourth is eta. *)
Theorem neutral_at_any_type
  {Γ pb t u A M s} :
  whnf Σ Γ A -> Σ ;;; Γ |- A : tSort s ->
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
  Σ ;;; Γ ⊢ t ≤D[pb] u : A.
Proof using hProdNe hShape.
  intros wA hA wt wu ht hu hne.
  destruct (hShape _ _ _ wA hA) as [[(s0 & ->)|(na & A0 & B0 & ->)]
                                   |[(i & univ & args & ->)|wneA]].
  - eapply cd_ne_type; [exact ht|exact hu|exact wt|exact wu|exact hne].
  - exact (hProdNe Γ pb t u na A0 B0 M wt wu ht hu hne).
  - eapply cd_ne_ind; [exact ht|exact hu|exact wt|exact wu|exact hne].
  - eapply cd_ne; [exact ht|exact hu|exact wneA|exact wt|exact wu|exact hne].
Qed.

(** The same at the CHECKING layer, which is what the six cases actually need:
    the type is normalised first, the two neutrals are already weak head
    normal forms, and [neutral_at_any_type] closes at the normal form. *)
Theorem neutral_conv_check
  {Γ pb t u A M} :
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ hSR hO2 hWhnfOf hValid hProdNe hShape.
  intros wt wu ht hu hne.
  destruct (hValid _ _ _ ht) as (s & hA).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  assert (huB : Σ ;;; Γ |- u : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hu]).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - exact wB.
  - apply red_typed_refl. exact htB.
  - apply whnf_ne. exact wt.
  - apply red_typed_refl. exact huB.
  - apply whnf_ne. exact wu.
  - exact (neutral_at_any_type wB
             (red_typed_target _ _ _ _ _ _ rA) wt wu htB huB hne).
Qed.

(** Packaging: a neutral comparison, whose inferred type is a type, injected
    at whatever type the two subjects have.  This is the interface the six
    neutral cases of (O8) use. *)
Theorem ne_to_check
  {Γ pb t u M A sM} :
  Σ ;;; Γ ⊢ t ~N[Conv] u ▹ M ->
  Σ ;;; Γ |- M : tSort sM ->
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ hSR hO2 hWhnfOf hValid hProdNe hShape.
  intros hne hM wt wu ht hu.
  destruct (hWhnfOf _ _ _ hM) as (B & rM & wB).
  eapply (neutral_conv_check wt wu ht hu).
  eapply cnw_red; [exact hne|exact hM|exact rM|exact wB].
Qed.

(** An assumption variable compares neutrally with itself using its typing
   premise, then injects into checking at its expected type. A variable bound
   to a definition instead belongs to the reduction case. *)
Lemma refl_at_tRel
  {Γ n A} :
  whne Σ Γ (tRel n) -> Σ ;;; Γ |- tRel n : A ->
  Σ ;;; Γ ⊢ tRel n ≤A[Conv] tRel n : A.
Proof using wfΣ hSR hO2 hWhnfOf hValid hProdNe hShape.
  intros w h.
  destruct (hValid _ _ _ h) as (s & hA).
  exact (ne_to_check (cn_Rel typing Σ Γ Conv n A h) hA w w h h).
Qed.

(** Opaque constants compare neutrally. Transparent constants unfold and use
   the reduction case instead. *)
Lemma complete_Const_opaque
  {Γ pb c decl u u'} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  decl.(cst_body) = None ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  Σ ;;; Γ ⊢ tConst c u ≤A[pb] tConst c u' : decl.(cst_type)@[u].
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hProdNe hShape.
  intros hwf hd hb hc hc' hcmp.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Const typing Σ Γ pb c decl u u' hwf hd hc hc' hcmp))
    as [ht hu].
  destruct (hValid _ _ _ ht) as (sM & hM).
  eapply (ne_to_check
            (cn_Const typing Σ Γ Conv c decl u u' hwf hd hc hc' hcmp) hM).
  - eapply whne_tConst; [exact hd|exact hb].
  - eapply whne_tConst; [exact hd|exact hb].
  - exact ht.
  - exact hu.
Qed.

(** A bare fixpoint is ALWAYS neutral: with no arguments the recursive one is
    never reached, so [whne_tFix_short] applies whenever the fixpoint unfolds
    and [whne_tFix_undef] when it does not.  This is what makes [cumul_Fix]
    close outright rather than splitting into a neutral half and a stepping
    half the way [cumul_App], [cumul_Case] and [cumul_Proj] do: those three
    have a subject that can be a redex, and a bare [tFix] cannot. *)
Lemma whne_tFix_bare {Γ mfix idx} : whne Σ Γ (tFix mfix idx).
Proof using Type.
  destruct (unfold_fix mfix idx) as [[narg fn]|] eqn:e.
  - eapply (whne_tFix_short _ _ _ _ [] narg fn e). now destruct narg.
  - eapply (whne_tFix_undef _ _ _ _ [] e).
Qed.

(** [cumul_Fix], goal 15, CLOSED. *)
Lemma complete_Fix
  {Γ pb mfix mfix' idx decl} :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤S[Conv] u : A) Γ mfix mfix' ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix mfix' ->
  Σ ;;; Γ ⊢ tFix mfix idx ≤A[pb] tFix mfix' idx : decl.(dtype).
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hProdNe hShape.
  intros hnth hwf hg hg' ht hb ht' hb' hwfx hwfx' hcvS hcvA.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Fix typing Σ Γ pb mfix mfix' idx decl hnth hwf hg hg'
                 ht hb ht' hb' hwfx hwfx' hcvS)) as [hty hty'].
  destruct (hValid _ _ _ hty) as (sM & hM).
  eapply (ne_to_check
            (cn_Fix typing Σ Γ Conv mfix mfix' idx decl hnth hwf hg hg'
               ht hb ht' hb' hwfx hwfx' hcvA) hM).
  - exact whne_tFix_bare.
  - exact whne_tFix_bare.
  - exact hty.
  - exact hty'.
Qed.

(** Cofixpoints are weak-head values, so use [cd_CoFix] directly. Normalize
   their declared type and use that reduction as the comparison reindexing
   the rule at the expected normal type. *)
Lemma complete_CoFix {Γ pb mfix mfix' idx decl} :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤S[Conv] u : A) Γ mfix mfix' ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix mfix' ->
  Σ ;;; Γ ⊢ tCoFix mfix idx ≤A[pb] tCoFix mfix' idx : decl.(dtype).
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hnth hwf hg hg' ht hb ht' hb' hwfx hwfx' hcvS hcvA.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_CoFix typing Σ Γ pb mfix mfix' idx decl hnth hwf hg hg'
                 ht hb ht' hb' hwfx hwfx' hcvS)) as [hty hty'].
  destruct (hValid _ _ _ hty) as (s & hA).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- tCoFix mfix idx : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hty]).
  assert (htB' : Σ ;;; Γ |- tCoFix mfix' idx : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hty']).
  assert (hS : Σ ;;; Γ |- tSort s : tSort (Sort.super s))
    by (apply type_Sort; [exact hwf|exact (typing_wf_sort wfΣ hA)]).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - exact wB.
  - apply red_typed_refl. exact htB.
  - exact (whnf_tCoFix _ _ _ _ []).
  - apply red_typed_refl. exact htB'.
  - exact (whnf_tCoFix _ _ _ _ []).
  - eapply cd_CoFix;
      [exact hnth|exact hwf|exact hg|exact hg'|exact ht|exact hb|exact ht'
      |exact hb'|exact hwfx|exact hwfx'|exact hcvA
      |exact (red_typed_target _ _ _ _ _ _ rA)|].
    exact (whred_algo hS hA (red_typed_whred rA)).
Qed.

(** The dual of [cc_red_prepend]: a strategy step in front of BOTH sides can
    also be removed.  This is where determinism does the work.  [cc_red] is the
    only rule of the checking layer, so the derivation reduces [t] to a weak
    head normal form; [t] takes a step, so it is not one already, so that
    reduction is not empty; and its first step is [t ⇝w t1] by [whred1_det].
    Removing it leaves the rest of the same sequence. *)
Lemma cc_red_strip {Γ pb t t1 u u1 A} :
  Σ ;;; Γ |- t ⇝w t1 -> Σ ;;; Γ |- u ⇝w u1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
  Σ ;;; Γ ⊢ t1 ≤A[pb] u1 : A.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  intros st su h. depelim h.
  rename r0 into rt, r1 into ru, w0 into wt, w1 into wu.
  assert (rt1 : red_typed typing Σ Γ B t1 t').
  { depelim rt.
    - exfalso. exact (whnf_whred1 (hTest := hTest) wt st).
    - rewrite (whred1_det st w0). exact rt. }
  assert (ru1 : red_typed typing Σ Γ B u1 u').
  { depelim ru.
    - exfalso. exact (whnf_whred1 (hTest := hTest) wu su).
    - rewrite (whred1_det su w0). exact ru. }
  eapply cc_red; [exact t0|exact r|exact w|exact rt1|exact wt|exact ru1|exact wu|].
  exact c.
Qed.

(** One-sided strips.  [cc_red_strip] above needs both sides to step, and the
    eta case needs to walk two reduction sequences of DIFFERENT lengths, so
    each side is peeled on its own. *)
Lemma cc_red_strip_l {Γ pb t t1 u A} :
  Σ ;;; Γ |- t ⇝w t1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t1 ≤A[pb] u : A.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  intros st h. depelim h.
  rename r0 into rt, r1 into ru, w0 into wt, w1 into wu.
  assert (rt1 : red_typed typing Σ Γ B t1 t').
  { depelim rt.
    - exfalso. exact (whnf_whred1 (hTest := hTest) wt st).
    - rewrite (whred1_det st w0). exact rt. }
  eapply cc_red; [exact t0|exact r|exact w|exact rt1|exact wt|exact ru|exact wu|].
  exact c.
Qed.

Lemma cc_red_strip_r {Γ pb t u u1 A} :
  Σ ;;; Γ |- u ⇝w u1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤A[pb] u1 : A.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  intros su h. depelim h.
  rename r0 into rt, r1 into ru, w0 into wt, w1 into wu.
  assert (ru1 : red_typed typing Σ Γ B u1 u').
  { depelim ru.
    - exfalso. exact (whnf_whred1 (hTest := hTest) wu su).
    - rewrite (whred1_det su w0). exact ru. }
  eapply cc_red; [exact t0|exact r|exact w|exact rt|exact wt|exact ru1|exact wu|].
  exact c.
Qed.

Lemma cc_red_strip_whred_l {Γ pb t t1 u A} :
  whred (Σ := Σ) Γ t t1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t1 ≤A[pb] u : A.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  induction 1 as [t0|t0 w0 v0 s0 _ ih]; [exact (fun h => h)|].
  intro h. exact (ih (cc_red_strip_l s0 h)).
Qed.

Lemma cc_red_strip_whred_r {Γ pb t u u1 A} :
  whred (Σ := Σ) Γ u u1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤A[pb] u1 : A.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  induction 1 as [u0|u0 w0 v0 s0 _ ih]; [exact (fun h => h)|].
  intro h. exact (ih (cc_red_strip_r s0 h)).
Qed.

(** Normalize both subjects for function eta, lifting their steps through the
   eta applications. The lemma below weakens one such step under the fresh
   assumption. *)
Lemma whred1_lift1 {Γ na A T t v} :
  wf_local Σ Γ -> wf_local Σ (Γ ,, vass na A) ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ ,, vass na A |- lift0 1 t ⇝w lift0 1 v.
Proof using wfΣ hDCR.
  intros wf wext hty st.
  assert (rc : ren_change (Σ := Σ) Γ (Γ ,, vass na A) (lift_renaming 1 0)).
  { exact (weakening_ren_change hDCR (Γ := Γ) (Γ' := [vass na A]) (Δ := []) wf wext). }
  rewrite !lift_rename.
  exact (whred1_rename hDCR rc st hty).
Qed.

(** A whole sequence, weakened the same way.  The typing is threaded because
    each step of [whred1_lift1] asks for one. *)
Lemma whred_lift1 {Γ na A T t v} :
  wf_local Σ Γ -> wf_local Σ (Γ ,, vass na A) ->
  Σ ;;; Γ |- t : T ->
  whred (Σ := Σ) Γ t v ->
  whred (Σ := Σ) (Γ ,, vass na A) (lift0 1 t) (lift0 1 v).
Proof using wfΣ hSR hDCR hTest hDeepSound hCaseIrrel.
  intros wf wext hty h.
  induction h as [t0|t0 w0 v0 s0 _ ih] in T, hty |- *; [constructor|].
  econstructor.
  - exact (whred1_lift1 wf wext hty s0).
  - exact (ih _ (hSR _ _ _ _ hty s0)).
Qed.

(** A sequence under an application, by [wh_app]. *)
Lemma whred_app_l {Γ f f' a} :
  whred (Σ := Σ) Γ f f' -> whred (Σ := Σ) Γ (tApp f a) (tApp f' a).
Proof using Type hDCR hTest hDeepSound hCaseIrrel.
  induction 1 as [f0|f0 g0 h0 s0 _ ih]; [constructor|].
  econstructor; [exact (wh_app _ _ _ _ _ s0)|exact ih].
Qed.

(** [cumul_η_fun], goal 28, CLOSED. *)
Lemma complete_eta_fun {Γ pb na t u A B} :
  lift_typing typing Σ Γ (j_vass na A) ->
  Σ ;;; Γ |- t : tProd na A B ->
  Σ ;;; Γ |- u : tProd na A B ->
  Σ ;;; Γ ,, vass na A ⊢ tApp (lift0 1 t) (tRel 0)
       ≤A[Conv] tApp (lift0 1 u) (tRel 0) : B ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : tProd na A B.
Proof using wfΣ hrel hSR hO2 hWhnfOf hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hj ht hu heta.
  assert (wf : wf_local Σ Γ) by exact (typing_wf_local ht).
  assert (wext : wf_local Σ (Γ ,, vass na A))
    by exact (All_local_env_snoc (decl := vass na A) wf hj).
  destruct (hWhnfOf _ _ _ ht) as (t' & rt & wt).
  destruct (hWhnfOf _ _ _ hu) as (u' & ru & wu).
  destruct (hValid _ _ _ ht) as (s & hP).
  eapply cc_red.
  - exact hP.
  - apply red_typed_refl. exact hP.
  - apply whnf_tProd.
  - exact rt.
  - exact wt.
  - exact ru.
  - exact wu.
  - eapply cd_eta_fun.
    + exact hj.
    + exact (red_typed_target _ _ _ _ _ _ rt).
    + exact (red_typed_target _ _ _ _ _ _ ru).
    + exact wt.
    + exact wu.
    + eapply cc_red_strip_whred_r;
        [exact (whred_app_l (whred_lift1 wf wext hu (red_typed_whred ru)))|].
      eapply cc_red_strip_whred_l;
        [exact (whred_app_l (whred_lift1 wf wext ht (red_typed_whred rt)))|].
      exact heta.
Qed.


(** [cumul_Const], goal 8, CLOSED, in its two halves.  An OPAQUE constant is
    neutral and goes through [ne_to_check]; a TRANSPARENT one is not, since
    [wh_delta] unfolds it, so both sides take one strategy step and
    [cc_red_prepend] reduces the case to the two instantiated bodies. *)
Lemma complete_Const
  (hInst : ConstBodyInstanceStatement Σ)
  {Γ pb c decl u u'} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  Σ ;;; Γ ⊢ tConst c u ≤A[pb] tConst c u' : decl.(cst_type)@[u].
Proof using wfΣ hrel hSR hO2 hWhnfOf hSpecTyped hValid hProdNe hShape hTest hDeepSound hDCR hCaseIrrel.
  intros hwf hd hc hc' hcmp.
  destruct (decl.(cst_body)) as [body|] eqn:hb.
  - destruct (hSpecTyped _ _ _ _ _
                (cumul_Const typing Σ Γ pb c decl u u' hwf hd hc hc' hcmp))
      as [ht hu].
    eapply cc_red_prepend.
    + eapply wh_delta; [exact hd|exact hb].
    + eapply wh_delta; [exact hd|exact hb].
    + exact ht.
    + exact hu.
    + destruct pb; [exact (hInst Γ c decl u u' body hd hb hc hc' hcmp ht)|].
      exact (hO6 Σ Γ _ _ _ (hInst Γ c decl u u' body hd hb hc hc' hcmp ht)).
  - exact (complete_Const_opaque hwf hd hb hc hc' hcmp).
Qed.


(** For record eta, the expected inductive type is already normal. Normalize
   both subjects, then apply the record-eta converse and [cd_eta_record]. *)
Lemma complete_eta_record (hEtaRec : EtaRecordConverseStatement Σ)
  {Γ pb t u p mdecl idecl cdecl pdecl univ args} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  Σ ;;; Γ |- t : mkApps (tInd p.(proj_ind) univ) args ->
  Σ ;;; Γ |- u : mkApps (tInd p.(proj_ind) univ) args ->
  Σ ;;; Γ ⊢ mkApps (tConstruct p.(proj_ind) 0 univ)
              (args ++ mapi (fun i _ =>
                 tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t)
                 idecl.(ind_projs))
       ≤A[Conv] mkApps (tConstruct p.(proj_ind) 0 univ)
              (args ++ mapi (fun i _ =>
                 tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u)
                 idecl.(ind_projs))
       : mkApps (tInd p.(proj_ind) univ) args ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : mkApps (tInd p.(proj_ind) univ) args.
Proof using wfΣ hWhnfOf hValid.
  intros hd ht hu heta.
  destruct (hValid _ _ _ ht) as (s & hA).
  destruct (hWhnfOf _ _ _ ht) as (t' & rt & wt).
  destruct (hWhnfOf _ _ _ hu) as (u' & ru & wu).
  destruct (hEtaRec Γ t u t' u' p mdecl idecl cdecl pdecl univ args
              hd ht hu rt wt ru wu heta) as [hlen halli].
  eapply cc_red.
  - exact hA.
  - apply red_typed_refl. exact hA.
  - apply whnf_tInd.
  - exact rt.
  - exact wt.
  - exact ru.
  - exact wu.
  - eapply cd_eta_record.
    + exact hd.
    + exact hlen.
    + exact (red_typed_target _ _ _ _ _ _ rt).
    + exact (red_typed_target _ _ _ _ _ _ ru).
    + exact wt.
    + exact wu.
    + exact halli.
Qed.

(* Normalize the projection scrutinees and inspect their weak-head
   comparison. Proof irrelevance prevents recovering a neutral comparison
   merely from neutral subjects. A normal projection itself must have a
   neutral scrutinee. *)
Lemma whnf_tProj_whne {Γ p t} : whnf Σ Γ (tProj p t) -> whne Σ Γ t.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  intro h. eapply whne_tProj_inv. eapply whnf_whne; [exact h|reflexivity].
Qed.

(** The scrutinee's own reduction, read under the projection.  [wh_proj_c] is
    the congruence and [hSR] keeps the typing at the FIXED type of the whole
    projection supplied at every intermediate term, which is what [red_typed]
    demands. *)
Lemma red_typed_proj {Γ T p t v} :
  Σ ;;; Γ |- tProj p t : T ->
  whred (Σ := Σ) Γ t v ->
  red_typed typing Σ Γ T (tProj p t) (tProj p v).
Proof using hSR.
  intros ht h. induction h as [t0|t0 w0 v0 s0 _ ih] in T, ht |- *.
  - apply red_typed_refl. exact ht.
  - eapply red_typed_step; [exact ht|exact (wh_proj_c _ _ _ _ _ s0)|].
    exact (ih _ (hSR _ _ _ _ ht (wh_proj_c _ _ _ _ _ s0))).
Qed.

(** A term that is not a weak head normal form takes a step.  This is
    [hWhnfOf] read backwards, not progress: the sequence it returns is not
    empty, and its first step is the one wanted. *)
Lemma whnf_or_step {Γ A t} :
  Σ ;;; Γ |- t : A -> (whnf Σ Γ t -> False) -> ∑ v, Σ ;;; Γ |- t ⇝w v.
Proof using hWhnfOf.
  intros ht hnw. destruct (hWhnfOf _ _ _ ht) as (v & r & wv).
  depelim r; [exfalso; exact (hnw wv)|]. eexists; eassumption.
Qed.





(** The two branches whose projections are redexes, [cd_Construct] and
    [cd_CoFix], share this shape: the scrutinee's normal form is not neutral,
    so the projection is not a weak head normal form either, so it steps; one
    step on each side is absorbed by [cc_red_prepend]; and what is left is
    [ProjStepStatement] at the normal form's own projection type, moved to
    the conclusion type by (O4) and [ProjTypeRedStatement]. *)
Lemma complete_Proj_step
  (hProjTyRed : ProjTypeRedStatement Σ) (hProjStep : ProjStepStatement Σ)
  {Γ pb p mdecl idecl cdecl pdecl u args c cn cn'} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = ind_npars mdecl ->
  Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
  red_typed typing Σ Γ (mkApps (tInd p.(proj_ind) u) args) c cn ->
  whnf Σ Γ cn -> whnf Σ Γ cn' ->
  (whne Σ Γ cn -> False) -> (whne Σ Γ cn' -> False) ->
  Σ ;;; Γ |- cn : mkApps (tInd p.(proj_ind) u) args ->
  Σ ;;; Γ |- cn' : mkApps (tInd p.(proj_ind) u) args ->
  Σ ;;; Γ ⊢ cn ≤D[Conv] cn' : mkApps (tInd p.(proj_ind) u) args ->
  Σ ;;; Γ |- tProj p cn : subst0 (c :: List.rev args) pdecl.(proj_type)@[u] ->
  Σ ;;; Γ |- tProj p cn' : subst0 (c :: List.rev args) pdecl.(proj_type)@[u] ->
  Σ ;;; Γ ⊢ tProj p cn ≤A[pb] tProj p cn'
       : subst0 (c :: List.rev args) pdecl.(proj_type)@[u].
Proof using hTestMove wfΣ hrel hO2 hWhnfOf hValid hO4 hTest hDeepSound hDCR hCaseIrrel.
  intros hd hlen hc rc wcn wcn' hne hne' hcn hcn' hcd hpcn hpcn'.
  destruct (whnf_or_step hpcn (fun h => hne (whnf_tProj_whne h))) as (v & sv).
  destruct (whnf_or_step hpcn' (fun h => hne' (whnf_tProj_whne h))) as (v' & sv').
  eapply cc_red_prepend; [exact sv|exact sv'|exact hpcn|exact hpcn'|].
  destruct (hValid _ _ _ hpcn) as (sT & hT).
  assert (hmove : Σ ;;; Γ ⊢ v ≤A[Conv] v'
                   : subst0 (c :: List.rev args) pdecl.(proj_type)@[u]).
  { eapply hO4;
      [exact (hProjStep Γ p mdecl idecl cdecl pdecl u args cn cn' v v'
                hd hlen wcn wcn' hcn hcn' hcd sv sv')
      |exact hT
      |exact (hProjTyRed Γ p mdecl idecl cdecl pdecl u args c cn sT
                hd hlen hc rc hT)]. }
  destruct pb; [exact hmove|exact (hO6 Σ Γ _ _ _ hmove)].
Qed.

(** [cumul_Proj], goal 14, CLOSED modulo the four statements above, and the
    two [ne_to_check] carries.  The six branches are the ones the banner of
    this section lists. *)
Lemma complete_Proj
  (hNeInd : NeutralIndTypeStatement Σ)
  (hProjIrrel : ProjIrrelevantStatement Σ)
  (hProjTyRed : ProjTypeRedStatement Σ)
  (hProjStep : ProjStepStatement Σ)
  {Γ pb p c c' u mdecl idecl cdecl pdecl args s} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = ind_npars mdecl ->
  (* the sort [cumul_Proj] now carries; the specification hands it over, so
     this direction only has to pass it on *)
  Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s ->
  Σ ;;; Γ ⊢ c ≤S[Conv] c' : mkApps (tInd p.(proj_ind) u) args ->
  Σ ;;; Γ ⊢ c ≤A[Conv] c' : mkApps (tInd p.(proj_ind) u) args ->
  Σ ;;; Γ ⊢ tProj p c ≤A[pb] tProj p c'
       : subst0 (c :: List.rev args) pdecl.(proj_type)@[u].
Proof using hTestMove wfΣ hrel hSR hO2 hWhnfOf hSpecTyped hValid hO4 hProdNe hShape hTest hDeepSound hDCR hCaseIrrel.
  intros hd hlen hs hcS hcA.
  destruct (hSpecTyped _ _ _ _ _ hcS) as [hc hc'].
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Proj typing Σ Γ pb p c c' u mdecl idecl cdecl pdecl args s
                 hd hlen hs hcS)) as [hpc hpc'].
  depelim hcA.
  rewrite (red_typed_at_whnf (hTest := hTest) (whnf_tInd _ _ _ _ _) r) in r0, r1, w, c0.
  clear r.
  rename t' into cn, u' into cn', r0 into rc, r1 into rc', w0 into wcn,
         w1 into wcn', c0 into hcd.
  assert (hcn : Σ ;;; Γ |- cn : mkApps (tInd p.(proj_ind) u) args)
    by exact (red_typed_target _ _ _ _ _ _ rc).
  assert (hcn' : Σ ;;; Γ |- cn' : mkApps (tInd p.(proj_ind) u) args)
    by exact (red_typed_target _ _ _ _ _ _ rc').
  assert (hpcn : Σ ;;; Γ |- tProj p cn
                 : subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
    by exact (whred_typed hpc (red_typed_whred (red_typed_proj hpc
                (red_typed_whred rc)))).
  assert (hpcn' : Σ ;;; Γ |- tProj p cn'
                  : subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
    by exact (whred_typed hpc' (red_typed_whred (red_typed_proj hpc'
                (red_typed_whred rc')))).
  eapply (conv_check_red_l hO2 (red_typed_proj hpc (red_typed_whred rc))).
  eapply (conv_check_red_r hO2 (red_typed_proj hpc' (red_typed_whred rc'))).
  depelim hcd.
  - (* cd_ne: an applied inductive is not neutral *)
    exfalso. exact (whne_tInd_False w0).
  - (* cd_ne_type: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_ne_ind *)
    destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
    noconf hhd. subst args0.
    destruct (hNeInd Γ cn cn' p.(proj_ind) u args M w0 w1 hcn c0)
      as (univ' & args' & hM & hlen' & hcnM).
    subst M.
    assert (hlen'' : #|args'| = ind_npars mdecl) by (rewrite hlen'; exact hlen).
    (* [type_Proj] and [cn_Proj] both carry the sort of the projection's
       instantiated type, and the instance here is a NEW one, so it comes from
       [hProjSort] rather than from the premises. *)
    destruct (hProjSort Γ p cn univ' mdecl idecl cdecl pdecl args'
                (typing_wf_local hcnM) hd hcnM (validity_mod gv hcnM) hlen'')
      as (_ & sM' & hsM' & _). cbn in hsM'.
    assert (hprojM : Σ ;;; Γ |- tProj p cn
                     : subst0 (cn :: List.rev args') pdecl.(proj_type)@[univ'])
      by (eapply type_Proj;
            [exact hd|exact hcnM|exact hlen''|exact hsM']).
    destruct (hValid _ _ _ hprojM) as (sM & hM).
    eapply (ne_to_check
              (cn_Proj typing Σ Γ Conv p cn cn' univ' mdecl idecl cdecl pdecl
                 args' sM' hd hlen'' hsM' c0) hM).
    + apply whne_tProj. exact w0.
    + apply whne_tProj. exact w1.
    + exact hpcn.
    + exact hpcn'.
  - (* cd_PI *)
    exact (complete_PI hpcn hpcn'
             (hProjIrrel Γ p mdecl idecl cdecl pdecl u args c hd hlen hc i)).
  - (* cd_eta_fun: its type is a product *)
    exfalso. now apply mkApps_tProd_inv in H as [_ [=]].
  - (* cd_eta_record *)
    destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
    noconf hhd.
    assert (hdi : declared_inductive Σ p.(proj_ind) mdecl idecl)
      by exact (proj1 (proj1 hd)).
    assert (hdi0 : declared_inductive Σ ind mdecl0 idecl0)
      by exact (proj1 (proj1 d)).
    rewrite <- H0 in hdi0.
    unshelve eapply declared_inductive_to_gen in hdi, hdi0; tea.
    destruct (declared_inductive_inj hdi0 hdi) as [em ei].
    assert (eind : ind = p.(proj_ind)) by (symmetry; exact H0).
    assert (enargs : nargs = ind_npars mdecl0) by reflexivity.
    clearbody ind nargs.
    subst ind nargs mdecl0 idecl0. subst args0.
    assert (enp : #|args| = p.(proj_npars))
      by (rewrite hlen; exact (proj2 (proj2 hd))).
    pose proof (hAl := Alli_nth_error _ _ _ _ _ _ a (proj1 (proj2 hd))).
    cbn in hAl. rewrite enp in hAl.
    assert (ep : mkProjection p.(proj_ind) p.(proj_npars) p.(proj_arg) = p)
      by (destruct p; reflexivity).
    rewrite ep in hAl.
    destruct (hValid _ _ _ hpcn) as (sT & hT).
    assert (hmove : Σ ;;; Γ ⊢ tProj p cn ≤A[Conv] tProj p cn'
                    : subst0 (c :: List.rev args) pdecl.(proj_type)@[u]).
    { eapply hO4;
        [exact hAl|exact hT
        |exact (hProjTyRed Γ p mdecl idecl cdecl pdecl u args c cn sT
                  hd hlen hc rc hT)]. }
    destruct pb; [exact hmove|exact (hO6 Σ Γ _ _ _ hmove)].
  - (* cd_Sort: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Prod: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Ind: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Construct: both projections are redexes *)
    eapply (complete_Proj_step hProjTyRed hProjStep hd hlen hc rc wcn wcn');
      [exact (fun h => whne_tConstruct_False h)
      |exact (fun h => whne_tConstruct_False h)
      |exact hcn|exact hcn'| |exact hpcn|exact hpcn'].
    eapply cd_Construct; eassumption.
  - (* cd_CoFix: both projections are redexes *)
    eapply (complete_Proj_step hProjTyRed hProjStep hd hlen hc rc wcn wcn');
      [exact (fun h => whne_tCoFix_False (args := []) h)
      |exact (fun h => whne_tCoFix_False (args := []) h)
      |exact hcn|exact hcn'| |exact hpcn|exact hpcn'].
    eapply cd_CoFix; eassumption.
Qed.


(* Split case completeness by whether both case terms are normal, both
   reduce, or only one reduces. The corresponding named obligations keep the
   neutral, reduction, and mixed cases separate. *)

Lemma whnf_tCase_whne {Γ ci pr t brs} :
  inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  whnf Σ Γ (tCase ci pr t brs) -> whne Σ Γ t.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  intros hlook h. eapply (whne_tCase_inv hlook).
  eapply whnf_whne; [exact h|reflexivity].
Qed.

Lemma red_typed_case {Γ T ci pr t v brs} :
  inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  Σ ;;; Γ |- tCase ci pr t brs : T ->
  whred (Σ := Σ) Γ t v ->
  red_typed typing Σ Γ T (tCase ci pr t brs) (tCase ci pr v brs).
Proof using hSR.
  intros hlook ht h. induction h as [t0|t0 w0 v0 s0 _ ih] in T, ht |- *.
  - apply red_typed_refl. exact ht.
  - (* [wh_case] now records a typing of the scrutinee, which [type_Case]
       supplies at every term of the sequence *)
    destruct (inversion_Case ht)
      as (indices & ps & mdecl & idecl & isdecl & hret & hc & hside & hbrs & _).
    pose proof (hstep := wh_case Σ Γ ci pr t0 w0 brs _ hc hlook s0).
    eapply red_typed_step; [exact ht|exact hstep|].
    exact (ih _ (hSR _ _ _ _ ht hstep)).
Qed.

(** Two weak head normal forms compared at an applied inductive type that
    DISAGREE on neutrality can only have been compared by [cd_PI] or by
    [cd_eta_record].  This is what confines the mixed outcome, and it is the
    one place where the rule by rule analysis of section 5d is still worth
    doing here: [cd_ne_ind] carries neutrality of both, [cd_Construct] and
    [cd_CoFix] give both a canonical head and so neither is neutral, and the
    remaining six rules cannot conclude at an applied inductive at all. *)
Lemma conv_whnf_ind_mixed {Γ pb t u i univ args} :
  Σ ;;; Γ ⊢ t ≤D[pb] u : mkApps (tInd i univ) args ->
  ((whne Σ Γ t × (whne Σ Γ u -> False))
   + ((whne Σ Γ t -> False) × whne Σ Γ u)) ->
  is_irrelevant typing Σ Γ (mkApps (tInd i univ) args)
  + (∑ pr mdecl0 idecl0 cdecl0 pdecl0,
       declared_projection Σ pr mdecl0 idecl0 cdecl0 pdecl0
       × (pr.(proj_ind) = i)).
Proof using Type.
  intros h hmix. depelim h.
  - (* cd_ne: an applied inductive is not neutral *)
    exfalso. exact (whne_tInd_False w).
  - (* cd_ne_type: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_ne_ind: both subjects are neutral *)
    exfalso. destruct hmix as [[hx hy]|[hx hy]]; [exact (hy w0)|exact (hx w)].
  - (* cd_PI *)
    now left.
  - (* cd_eta_fun: its type is a product *)
    exfalso. now apply mkApps_tProd_inv in H as [_ [=]].
  - (* cd_eta_record: the type is a RECORD *)
    right. destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd _].
    noconf hhd. do 5 eexists. split; [eassumption|reflexivity].
  - (* cd_Sort: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Prod: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Ind: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Construct: neither subject is neutral *)
    exfalso. destruct hmix as [[hx _]|[_ hy]];
      [exact (whne_tConstruct_False hx)|exact (whne_tConstruct_False hy)].
  - (* cd_CoFix: neither subject is neutral *)
    exfalso. destruct hmix as [[hx _]|[_ hy]];
      [exact (whne_tCoFix_False (args := []) hx)
      |exact (whne_tCoFix_False (args := []) hy)].
Qed.




(** The three way split, at the two normalised scrutinees.  [hWhnfOf] is what
    decides which of the three outcomes obtains, on each side independently:
    the sequence it returns is empty exactly when the case term is already a
    weak head normal form. *)
Lemma complete_Case_at_whnf
  (hCaseNe : CaseNeutralStatement Σ) (hCaseStep : CaseStepStatement Σ)
  (hCaseMix : CaseMixedStatement Σ)
  {Γ pb ci p p' pty ps c cn cn' brs brs' typs indices mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  (* [wh_case] and [whne_tCase] now read the relevance off the inductive's
     DECLARATION, so the congruence at a match is the relevant one; an
     irrelevant match either fires [wh_iota_irrel] or is stuck by
     [whne_tCase_irrel], neither of which walks into the scrutinee. *)
  inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                     ptm brs ->
  cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
                  (compare_universe Σ Conv) Γ p p' pty ps ->
  cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ p brs brs' typs ->
  whnf Σ Γ cn -> whnf Σ Γ cn' ->
  Σ ;;; Γ |- cn : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  Σ ;;; Γ |- cn' : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  Σ ;;; Γ ⊢ cn ≤D[Conv] cn'
       : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  Σ ;;; Γ |- tCase ci p cn brs : mkApps ptm (indices ++ [c]) ->
  Σ ;;; Γ |- tCase ci p' cn' brs' : mkApps ptm (indices ++ [c]) ->
  Σ ;;; Γ ⊢ tCase ci p cn brs ≤A[pb] tCase ci p' cn' brs'
       : mkApps ptm (indices ++ [c]).
Proof using wfΣ hrel hO2 hWhnfOf hTest hDeepSound hDCR hCaseIrrel.
  cbn zeta. intros hdecl hlook hret hside hbrty hpred hbrs wcn wcn' hcn hcn' hcd
    htcn htcn'.
  destruct (hWhnfOf _ _ _ htcn) as (v & rv & wv).
  destruct (hWhnfOf _ _ _ htcn') as (v' & rv' & wv').
  depelim rv; depelim rv'.
  - (* both sides are already normal, so both scrutinees are neutral *)
    exact (hCaseNe Γ pb ci p p' pty ps c cn cn' brs brs' typs indices mdecl
             idecl hdecl hret hside hbrty hpred hbrs hcn hcn'
             (whnf_tCase_whne hlook wv) (whnf_tCase_whne hlook wv') hcd htcn htcn').
  - (* the right side steps, the left one does not *)
    assert (hmix : (whne Σ Γ cn × (whne Σ Γ cn' -> False))
                   + ((whne Σ Γ cn -> False) × whne Σ Γ cn')).
    { left. split; [exact (whnf_tCase_whne hlook wv)|].
      intro hn.
      exact (whne_whred1 (hTest := hTest)
               (whne_tCase _ _ _ _ _ _ _ hcn' hlook hn) w). }
    exact (hCaseMix Γ pb ci p p' pty ps c cn cn' brs brs' typs indices mdecl
             idecl hdecl hret hside hbrty hpred hbrs wcn wcn' hcn hcn' hcd hmix
             (conv_whnf_ind_mixed hcd hmix) htcn htcn').
  - (* the left side steps, the right one does not *)
    assert (hmix : (whne Σ Γ cn × (whne Σ Γ cn' -> False))
                   + ((whne Σ Γ cn -> False) × whne Σ Γ cn')).
    { right. split; [|exact (whnf_tCase_whne hlook wv')].
      intro hn.
      exact (whne_whred1 (hTest := hTest)
               (whne_tCase _ _ _ _ _ _ _ hcn hlook hn) w). }
    exact (hCaseMix Γ pb ci p p' pty ps c cn cn' brs brs' typs indices mdecl
             idecl hdecl hret hside hbrty hpred hbrs wcn wcn' hcn hcn' hcd hmix
             (conv_whnf_ind_mixed hcd hmix) htcn htcn').
  - (* both sides step *)
    assert (hstep : Σ ;;; Γ ⊢ v0 ≤A[Conv] v1
                    : mkApps (it_mkLambda_or_LetIn
                                (case_predicate_context ci.(ci_ind) mdecl idecl p)
                                p.(preturn)) (indices ++ [c]))
      by exact (hCaseStep Γ ci p p' pty ps c cn cn' brs brs' typs indices mdecl
                  idecl v0 v1 hdecl hret hside hbrty hpred hbrs wcn wcn' hcn
                  hcn' hcd htcn htcn' w w0).
    eapply cc_red_prepend; [exact w|exact w0|exact htcn|exact htcn'|].
    destruct pb; [exact hstep|exact (hO6 Σ Γ _ _ _ hstep)].
Qed.

(** [cumul_Case], goal 13, CLOSED modulo the three statements above.  The
    scrutinees are normalised, [wh_case] carries their reductions under the
    two case terms, (O13) absorbs them, and [complete_Case_at_whnf] does the
    rest.  No transitivity is used. *)
Lemma complete_Case
  (hCaseNe : CaseNeutralStatement Σ) (hCaseStep : CaseStepStatement Σ)
  (hCaseMix : CaseMixedStatement Σ)
  {Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  (* [wh_case] and [whne_tCase] now read the relevance off the inductive's
     DECLARATION, so the congruence at a match is the relevant one; an
     irrelevant match either fires [wh_iota_irrel] or is stuck by
     [whne_tCase_irrel], neither of which walks into the scrutinee. *)
  inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                     ptm brs ->
  (* the three MIRROR premises the rule now carries; this direction receives
     them and passes them on. *)
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl idecl
                       indices' predctx' ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl idecl
                     ptm' brs' ->
  cumul_predicate
    (fun Δ t u A => (Σ ;;; Δ ⊢ t ≤S[Conv] u : A) × (Σ ;;; Δ ⊢ t ≤A[Conv] u : A))
    (compare_universe Σ Conv) Γ p p' pty ps ->
  Σ ;;; Γ ⊢ c ≤S[Conv] c'
       : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  Σ ;;; Γ ⊢ c ≤A[Conv] c'
       : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  cumul_branches
    (fun Δ t u A => (Σ ;;; Δ ⊢ t ≤S[Conv] u : A) × (Σ ;;; Δ ⊢ t ≤A[Conv] u : A))
    Γ p brs brs' typs ->
  Σ ;;; Γ ⊢ tCase ci p c brs ≤A[pb] tCase ci p' c' brs'
       : mkApps ptm (indices ++ [c]).
Proof using wfΣ hrel hSR hO2 hWhnfOf hSpecTyped hTest hDeepSound hDCR hCaseIrrel.
  cbn zeta. intros hdecl hlook hret hside hbrty hret' hside' hbrty' hpred hcS hcA hbrs.
  assert (hpredS : cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤S[Conv] u : A)
                     (compare_universe Σ Conv) Γ p p' pty ps)
    by exact (cumul_predicate_impl hpred (fun _ _ _ _ h => fst h)).
  assert (hbrsS : cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤S[Conv] u : A)
                    Γ p brs brs' typs)
    by exact (cumul_branches_impl hbrs (fun _ _ _ _ h => fst h)).
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Case typing Σ Γ pb ci p p' pty ps ps' c c' brs brs' typs
                 indices indices' mdecl idecl hdecl hret hside hbrty
                 hret' hside' hbrty' hpredS hcS hbrsS))
    as [htc htc'].
  depelim hcA.
  rewrite (red_typed_at_whnf (hTest := hTest) (whnf_tInd _ _ _ _ _) r) in r0, r1, w, c0.
  clear r.
  rename t' into cn, u' into cn', r0 into rc, r1 into rc', w0 into wcn,
         w1 into wcn', c0 into hcd.
  assert (hcn : Σ ;;; Γ |- cn
                : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices))
    by exact (red_typed_target _ _ _ _ _ _ rc).
  assert (hcn' : Σ ;;; Γ |- cn'
                 : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices))
    by exact (red_typed_target _ _ _ _ _ _ rc').
  assert (htcn : Σ ;;; Γ |- tCase ci p cn brs
                 : mkApps (it_mkLambda_or_LetIn
                             (case_predicate_context ci.(ci_ind) mdecl idecl p)
                             p.(preturn)) (indices ++ [c]))
    by exact (whred_typed htc (red_typed_whred (red_typed_case hlook htc
                (red_typed_whred rc)))).
  assert (htcn' : Σ ;;; Γ |- tCase ci p' cn' brs'
                  : mkApps (it_mkLambda_or_LetIn
                              (case_predicate_context ci.(ci_ind) mdecl idecl p)
                              p.(preturn)) (indices ++ [c]))
    by exact (whred_typed htc' (red_typed_whred (red_typed_case hlook htc'
                (red_typed_whred rc')))).
  eapply (conv_check_red_l hO2 (red_typed_case hlook htc (red_typed_whred rc))).
  eapply (conv_check_red_r hO2 (red_typed_case hlook htc' (red_typed_whred rc'))).
  exact (complete_Case_at_whnf hCaseNe hCaseStep hCaseMix hdecl hlook hret hside hbrty
           (cumul_predicate_impl hpred (fun _ _ _ _ h => snd h))
           (cumul_branches_impl hbrs (fun _ _ _ _ h => snd h))
           wcn wcn' hcn hcn' hcd htcn htcn').
Qed.

(* The historical case-by-case completeness inventory is in
   [proof-commentary-legacy.md]. Current dependencies are explicit in the
   theorem signatures above. *)

End Completeness.
