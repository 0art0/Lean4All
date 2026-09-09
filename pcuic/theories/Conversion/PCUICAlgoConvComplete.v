(* Distributed under the terms of the MIT license. *)
(** * (O8) Completeness: the specification is contained in the algorithm.

    [SpecImpliesAlgoStatement] of PCUICAlgoConv.v.  This is the hard direction
    of (O9), and the file is organised so that what it costs is visible rather
    than hidden inside one large induction.

    ** The shape of every case

    Every algorithmic derivation is a [cc_red], so every case of the induction
    has to produce weak head normal forms of the TYPE and of BOTH terms before
    it can say anything.  That is why this file takes weak head normalisation
    as an input ([hWhnfOf]) rather than deriving it: it is proved, as
    [whnf_of] of Conversion/PCUICAlgoConvSym.v, from [NormalizationIn] plus
    the five progress residues, and restating it here keeps this file
    independent of that one's context.

    ** The three groups of rules

    The 29 rules of [cumulSpec0] fall into three groups, and the groups need
    quite different things.

    - The ten REDUCTION rules ([cumul_beta] through [cumul_proj]) are all head
      redexes, so each of them is one step of the deterministic strategy.
      Section 1 proves once and for all that a strategy step is an
      algorithmic conversion, and every one of the ten then closes by exhibiting
      its redex as a [whred1] step.  This group costs nothing new.

    - The CONGRUENCE rules split.  [cumul_Sort], [cumul_Prod], [cumul_Ind] and
      [cumul_Construct] have a matching algorithmic rule whose premises are the
      same ones, and they close directly.  [cumul_App], [cumul_Case],
      [cumul_Proj], [cumul_Fix], [cumul_CoFix] and [cumul_Const] do NOT: the
      algorithm has no congruence for them at the whnf layer, only the neutral
      rules, which demand that both sides be neutral.  A specification
      congruence carries no such premise, so these cases have to case on
      whether the term is neutral or steps, and in the stepping case they need
      transitivity.  [cumul_Lambda] and [cumul_LetIn] are the two the
      algorithm answers by REDUCING instead, one step on each side, so they
      need no transitivity either; section 3d does both.

    - The four STRUCTURAL rules are [cumul_Refl] (a local replay of
      [algo_refl_term]), [cumul_Cumul] (which is (O4)), [cumul_Sym] (which is
      (O5)) and [cumul_Trans].  Transitivity was expected to be the one
      genuinely hard input, needing confluence of [red1] and Newman's lemma.
      Section 4 shows it is not: [cc_red] is the only rule of the checking
      layer, so two composable derivations reduce the same type and the same
      middle term to weak head normal form, and [whnf_unique], which rests on
      [whred1_det] alone, makes those normal forms equal.  Transitivity of the
      checking layer therefore follows from transitivity at the WHNF layer,
      with no confluence and no normalisation in the argument.  That is what
      the deterministic strategy buys.

    Nothing in this file is [admit]ted.  What is not proved is a named
    hypothesis of the section, and the list of them IS the remaining cost of
    (O8). *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICWfUniverses PCUICSN PCUICNormal
     PCUICAlgoConv PCUICAlgoConvProps PCUICWhnfProgress PCUICTypeShape PCUICWhnfTypeShape PCUICAlgoConvRename
     PCUICSigmaCalculus PCUICWeakeningTyp.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context {cf : checker_flags} {no : normalizing_flags}
        {Σ : global_env_ext} {wfΣ : wf Σ} {normΣ : NormalizationIn Σ}
        {hrel : relevance_exclusive Σ}.

(** (O1) at [whred1]. *)
Context (hSR : whred1_subject_reduction (Σ := Σ)).

(** (O2), which [retype_along_red] consumes to move a term along the type's
    reduction. *)
Context (hO2 : @Whred1CumulSpecStatement cf).

(** Weak head normalisation, in the form [cc_red] consumes.  NOT a gap: this
    is [whnf_of] of Conversion/PCUICAlgoConvSym.v, proved there from
    [NormalizationIn] and the five progress residues of
    Conversion/PCUICNoBlock.v.  It is restated as a hypothesis so that this
    file does not inherit that file's whole context. *)
Context (hWhnfOf : forall Γ A t,
            Σ ;;; Γ |- t : A -> ∑ u, red_typed typing Σ Γ A t u × whnf Σ Γ u).

(** Well-typedness of both sides of a specification conversion.  NOT a gap:
    this is [cumulSpec0_typing] of PCUICCumulTyping.v, which is proved and
    ends in [Qed], modulo the [cumul_typing_gaps] record its clients supply.
    Restated here so that this file does not take that record. *)
Context (hSpecTyped : forall Γ pb t u A,
            Σ ;;; Γ ⊢ t ≤S[pb] u : A ->
            (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A)).

(** Validity.  Proved modulo [validity_gaps] of PCUICValidityFull.v, three of
    whose five global-head cases are closed on this branch. *)
Context (hValid : forall Γ t T, Σ ;;; Γ |- t : T -> ∑ s, Σ ;;; Γ |- T : tSort s).

(** The one case Conversion/PCUICAlgoConvRename.v parks, reached here through
    the weakening of a strategy step that the eta case of section 5b needs. *)
Context (hIotaIrrelRen : whred1_rename_iota_irrel Σ).

(** (O4), proved in Conversion/PCUICAlgoConvType.v. *)
Context (hO4 : forall Γ pb t u A B s,
            Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ |- B : tSort s ->
            Σ ;;; Γ ⊢ A ≤A[Cumul] B : tSort s -> Σ ;;; Γ ⊢ t ≤A[pb] u : B).

(** (O6), PROVED: [conv_implies_cumul] of Conversion/PCUICAlgoConvProps.v is
    this statement verbatim, ending in [Qed.] under no hypothesis beyond [cf]
    and [Σ].  It was parked here as an assumption for a while because the
    (O6) note in PCUICAlgoConv.v's [OpenStatements] section describes what the
    proof should be without recording that it exists, unlike the (O4) note. *)
Definition hO6 : @ConvImpliesCumulStatement cf := @conv_implies_cumul cf.

(* ========================================================================== *)
(** * 1. A strategy step is an algorithmic conversion                         *)
(*                                                                            *)
(*  The algorithmic counterpart of (O2), and what the ten reduction rules of  *)
(*  the specification all reduce to.  The proof is the observation that makes *)
(*  the deterministic strategy worth having: if [t] steps to [v], then [t]    *)
(*  and [v] have the SAME weak head normal form, so [cc_red] can send both    *)
(*  sides to it and close by [cd_Refl] without comparing anything.            *)
(* ========================================================================== *)

Lemma whred1_algo {Γ t v A s} :
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ |- t : A ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ ⊢ t ≤A[Conv] v : A.
Proof using wfΣ hSR hO2 hWhnfOf.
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
  - apply cd_Refl. exact (red_typed_target _ _ _ _ _ _ rv).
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
Proof using wfΣ hSR hO2 hWhnfOf.
  intros hA ht st.
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  destruct (hWhnfOf _ _ _ (whred_typed htB st)) as (v' & rv & wv).
  eapply cc_red;
    [exact hA|exact rA|exact wB
    |exact (whred_red_typed _ _ htB st rv)|exact wv|exact rv|exact wv|].
  apply cd_Refl. exact (red_typed_target _ _ _ _ _ _ rv).
Qed.

(* ========================================================================== *)
(** * 2. The ten reduction rules ARE strategy steps                           *)
(*                                                                            *)
(*  Eight of the ten are literally one of the head rules of [whred1], modulo  *)
(*  the shape of a side condition.  [cumul_fix] needs a spine lemma, because  *)
(*  [wh_fix] fires at the exact arity of the fixpoint while the specification *)
(*  rule fires at any spine long enough to expose the recursive argument.     *)
(*  [cumul_iota_irrel] is the one that is NOT a strategy step; see section 3. *)
(* ========================================================================== *)

(** One step under an application spine.  [wh_app] carries no side condition,
    so this is unconditional. *)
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
Lemma fix_whred1 {Γ mfix idx args narg fn arg Targ} :
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg args = true ->
  nth_error args narg = Some arg ->
  Σ ;;; Γ |- arg : Targ -> is_relevant typing Σ Γ Targ ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args ⇝w mkApps fn args.
Proof using Type.
  intros hu hc he ha hr.
  assert (hct : isConstruct_app arg = true)
    by (unfold is_constructor in hc; now rewrite he in hc).
  destruct (nth_error_app_split he) as (l1 & l2 & e & hl1).
  subst args.
  replace (l1 ++ arg :: l2) with ((l1 ++ [arg]) ++ l2)
    by (rewrite <- app_assoc; reflexivity).
  rewrite !(mkApps_app _ (l1 ++ [arg]) l2).
  apply whred1_mkApps.
  rewrite (mkApps_app (tFix mfix idx) l1 [arg]). cbn [mkApps].
  eapply wh_fix; [exact hu|exact hl1|exact hct|exact ha|exact hr].
Qed.

(* ========================================================================== *)
(** * 3. The cases of (O8) that close with no new input                       *)
(*                                                                            *)
(*  Twenty of the twenty nine here; transitivity in section 4 and the two eta *)
(*  rules in sections 5b and 5c make twenty three: the nine reduction rules   *)
(*  that are strategy steps, the three structural rules other than symmetry,  *)
(*  the two type formers, [cumul_Construct], [cumul_Lambda], [cumul_LetIn],   *)
(*  [cumul_Fix], [cumul_CoFix], [cumul_Const], [cumul_η_fun] and              *)
(*  [cumul_η_record].  One more is closed in                                  *)
(*  PART: [cumul_Ind] at a sort, which is the only type its algorithmic rule  *)
(*  concludes at.  [cumul_LetIn] rests on one substitution hypothesis,        *)
(*  [cumul_Const] on one universe instance hypothesis and [cumul_η_record] on *)
(*  the converse of (O10),                                                    *)
(*  each stated and argued for on the spot.  Each lemma is stated in exactly  *)
(*  the shape the corresponding case of [cumulSpec0_ind_all] presents, so     *)
(*  that assembling the induction is mechanical once the rest are settled.    *)
(*  What is left, and why, is listed at the end of the file.                  *)
(* ========================================================================== *)

(** The workhorse for the nine reduction rules.  A rule that is a strategy
    step needs nothing beyond section 1: rebuild the rule's own specification
    derivation from its premises to get the left side typed, then normalise. *)
Lemma complete_step {Γ pb t v A} :
  Σ ;;; Γ ⊢ t ≤S[pb] v : A ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ ⊢ t ≤A[pb] v : A.
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  intros hs st.
  destruct (hSpecTyped _ _ _ _ _ hs) as [ht _].
  destruct (hValid _ _ _ ht) as (s & hA).
  destruct pb; [exact (whred1_algo hA ht st)|].
  exact (hO6 Σ Γ t v A (whred1_algo hA ht st)).
Qed.

(** ** 3a. The nine reduction rules *)

(** [cumul_beta], goal 17. *)
Lemma complete_beta {Γ pb na A t a B} :
  lift_typing typing Σ Γ (j_vass na A) ->
  Σ ;;; Γ ,, vass na A |- t : B ->
  Σ ;;; Γ |- a : A ->
  Σ ;;; Γ ⊢ tApp (tLambda na A t) a ≤A[pb] t {0 := a} : B {0 := a}.
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  intros hj ht ha.
  apply complete_step; [now eapply cumul_beta|apply wh_beta].
Qed.

(** [cumul_zeta], goal 18. *)
Lemma complete_zeta {Γ pb na A t a B} :
  lift_typing typing Σ Γ (j_vdef na a A) ->
  Σ ;;; Γ ,, vdef na a A |- t : B ->
  Σ ;;; Γ ⊢ tLetIn na a A t ≤A[pb] t {0 := a} : B {0 := a}.
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  intros hj ht.
  apply complete_step; [now eapply cumul_zeta|apply wh_zeta].
Qed.

(** [cumul_rel], goal 19. *)
Lemma complete_rel {Γ pb i body decl} :
  wf_local Σ Γ ->
  nth_error Γ i = Some decl ->
  decl_body decl = Some body ->
  Σ ;;; Γ ⊢ tRel i ≤A[pb] lift0 (S i) body : lift0 (S i) (decl_type decl).
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  intros hwf he hb.
  apply complete_step; [now eapply cumul_rel|exact (rel_whred1 he hb)].
Qed.

(** [cumul_iota_rel], goal 20.  The premises of [wh_iota] are a sublist of
    this rule's own. *)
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
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  cbn zeta. intros hdecl hty hirrel hret hside hbr hnth hlen.
  apply complete_step.
  - now eapply cumul_iota_rel.
  - now eapply wh_iota.
Qed.

(** [cumul_fix], goal 22.  The spine lemma of section 2 is the whole of the
    difference between the two rules. *)
Lemma complete_fix {Γ pb mfix idx args narg fn arg Targ T} :
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg args = true ->
  nth_error args narg = Some arg ->
  Σ ;;; Γ |- arg : Targ ->
  is_relevant typing Σ Γ Targ ->
  Σ ;;; Γ ⊢ mkApps (tFix mfix idx) args ≤A[pb] mkApps fn args : T.
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  intros hty hu hc he ha hr.
  apply complete_step.
  - now eapply cumul_fix.
  - exact (fix_whred1 hu hc he ha hr).
Qed.

(** [cumul_cofix_case], goal 23. *)
Lemma complete_cofix_case {Γ pb ip p mfix idx args narg fn brs T} :
  Σ ;;; Γ |- tCase ip p (mkApps (tCoFix mfix idx) args) brs : T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  Σ ;;; Γ ⊢ tCase ip p (mkApps (tCoFix mfix idx) args) brs
       ≤A[pb] tCase ip p (mkApps fn args) brs : T.
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  intros hty hu.
  apply complete_step; [now eapply cumul_cofix_case|now eapply wh_cofix_case].
Qed.

(** [cumul_cofix_proj], goal 24. *)
Lemma complete_cofix_proj {Γ pb p mfix idx args narg fn T} :
  Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix idx) args) : T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  Σ ;;; Γ ⊢ tProj p (mkApps (tCoFix mfix idx) args)
       ≤A[pb] tProj p (mkApps fn args) : T.
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  intros hty hu.
  apply complete_step; [now eapply cumul_cofix_proj|now eapply wh_cofix_proj].
Qed.

(** [cumul_delta], goal 25. *)
Lemma complete_delta {Γ pb c decl body u} :
  declared_constant Σ c decl ->
  Σ ;;; Γ |- tConst c u : decl.(cst_type)@[u] ->
  decl.(cst_body) = Some body ->
  Σ ;;; Γ ⊢ tConst c u ≤A[pb] body@[u] : decl.(cst_type)@[u].
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  intros hd hty hb.
  apply complete_step; [now eapply cumul_delta|now eapply wh_delta].
Qed.

(** [cumul_proj], goal 26. *)
Lemma complete_proj {Γ pb p args u arg T} :
  Σ ;;; Γ |- tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) : T ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  Σ ;;; Γ ⊢ tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) ≤A[pb] arg : T.
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  intros hty he.
  apply complete_step; [now eapply cumul_proj|now eapply wh_proj].
Qed.


(** ** 3b. The four structural rules and the two type formers *)

(** [cumul_Refl], goal 3.  The type is normalised first, the term retyped
    along that reduction and normalised in turn, and [cd_Refl] closes it:
    both sides are the same term, so they have the same weak head normal
    form. *)
Lemma complete_Refl {Γ pb t A} :
  Σ ;;; Γ |- t : A -> Σ ;;; Γ ⊢ t ≤A[pb] t : A.
Proof using wfΣ hSR hO2 hWhnfOf hValid.
  intro ht.
  destruct (hValid _ _ _ ht) as (s & hA).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  destruct (hWhnfOf _ _ _ htB) as (t' & rt & wt).
  eapply cc_red; [exact hA|exact rA|exact wB|exact rt|exact wt|exact rt|exact wt|].
  apply cd_Refl. exact (red_typed_target _ _ _ _ _ _ rt).
Qed.

(** [cumul_Cumul], goal 4.  This is (O4) verbatim, which is the whole reason
    (O4) is stated as an admissibility rather than added to the system. *)
Lemma complete_Cumul {Γ pb t u A B s} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
  Σ ;;; Γ |- B : tSort s ->
  Σ ;;; Γ ⊢ A ≤A[Cumul] B : tSort s ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : B.
Proof using hO4. intros h hB hAB. exact (hO4 Γ pb t u A B s h hB hAB). Qed.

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
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ pb s s' ->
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
  - apply whnf_tSort.
  - apply red_typed_refl. exact hts.
  - apply whnf_tSort.
  - apply red_typed_refl. exact hts'.
  - apply whnf_tSort.
  - eapply cd_Sort;
      [exact hwf|exact ws|exact ws'|now apply wf_sort_super|exact hc|].
    reflexivity.
Qed.

(** [cumul_Prod], goal 11.  [cd_Prod] takes these premises with [S]
    instantiated to the specification's own [Sort.sort_of_product s1 s2].  The
    one thing the specification rule does not carry is the MIRROR binder
    judgement, and it is derivable rather than debt: the rule pins the sort
    [s1] and its conversion premise is at [tSort s1], so the right-hand
    domain is typed at [tSort s1] on the nose, and [eq_binder_annot]
    transports the relevance.  This is the same derivation
    [cumulSpec0_typing] makes at this rule. *)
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
  - apply whnf_tSort.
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

(** [cumul_Construct], goal 6.  [cd_Construct] concludes at an ARBITRARY type
    read off its two typing premises, exactly as the specification rule does,
    so this case needs no analysis of the type at all: normalise it, retype
    both spines along that reduction, and apply the rule.  The two spines are
    already weak head normal forms, being constructor applications, so the two
    term reductions of [cc_red] are reflexivities. *)
Lemma complete_Construct {Γ pb i k u u' A args args' typs mdecl idecl cdecl} :
  wf_local Σ Γ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  All3 (fun t v B => Σ ;;; Γ ⊢ t ≤S[Conv] v : B) args args' typs ->
  All3 (fun t v B => Σ ;;; Γ ⊢ t ≤A[Conv] v : B) args args' typs ->
  Σ ;;; Γ |- mkApps (tConstruct i k u) args : A ->
  Σ ;;; Γ ⊢ mkApps (tConstruct i k u) args
       ≤A[pb] mkApps (tConstruct i k u') args' : A.
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  intros hwf hdecl hc hc' hcmp hallS hallA hty.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Construct typing Σ Γ pb i k u u' A args args' typs
                 mdecl idecl cdecl hwf hdecl hc hc' hcmp hallS hty))
    as [_ hty'].
  destruct (hValid _ _ _ hty) as (s & hA).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- mkApps (tConstruct i k u) args : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hty]).
  assert (htB' : Σ ;;; Γ |- mkApps (tConstruct i k u') args' : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hty']).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - exact wB.
  - apply red_typed_refl. exact htB.
  - apply whnf_tConstruct.
  - apply red_typed_refl. exact htB'.
  - apply whnf_tConstruct.
  - eapply cd_Construct;
      [exact hwf|exact hdecl|exact hc|exact hc'|exact hcmp|exact hallA
      |exact htB|exact htB'].
Qed.

(** [cumul_Ind], goal 5, at a type whose weak head normal form is a SORT.
    [cd_Ind] pins its conclusion to a sort, unlike [cd_Construct], so this is
    the case that rule covers; section 5 records what the other case costs and
    why it is not a defect of the rule. *)
Lemma complete_Ind_at_sort {Γ pb i u u' s args args' typs mdecl idecl} :
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  All3 (fun t v B => Σ ;;; Γ ⊢ t ≤S[Conv] v : B) args args' typs ->
  All3 (fun t v B => Σ ;;; Γ ⊢ t ≤A[Conv] v : B) args args' typs ->
  Σ ;;; Γ |- mkApps (tInd i u) args : tSort s ->
  Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤A[pb] mkApps (tInd i u') args' : tSort s.
Proof using wfΣ hSpecTyped.
  intros hwf hdecl hc hc' hcmp hallS hallA hty.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Ind typing Σ Γ pb i u u' (tSort s) args args' typs
                 mdecl idecl hwf hdecl hc hc' hcmp hallS hty))
    as [_ hty'].
  assert (hS : Σ ;;; Γ |- tSort s : tSort (Sort.super s))
    by (apply type_Sort; [exact hwf|exact (typing_wf_sort wfΣ hty)]).
  eapply cc_red.
  - exact hS.
  - apply red_typed_refl. exact hS.
  - apply whnf_tSort.
  - apply red_typed_refl. exact hty.
  - apply whnf_tInd.
  - apply red_typed_refl. exact hty'.
  - apply whnf_tInd.
  - eapply cd_Ind;
      [exact hwf|exact hdecl|exact hc|exact hc'|exact hcmp|exact hallA
      |exact hty|exact hty'].
Qed.


(** ** 3d. The two binder congruences whose subjects step *)

(*  [cumul_Lambda] and [cumul_LetIn] are the two congruences the algorithm    *)
(*  answers by REDUCING rather than by a rule of its own, and each of them    *)
(*  reduces with exactly one step on each side.  So neither of them needs     *)
(*  transitivity, and what they share is the lemma that says so.              *)

(** One step on EACH side, prepended to a checking derivation of the two
    reducts.  [cc_red] is the only rule of the checking layer, so [depelim]
    exposes the given derivation's own type reduction and its two term
    reductions; [retype_along_red] moves the two SOURCES along the type
    reduction and [red_typed_step] puts the extra step in front of each term
    reduction.

    Conversion/PCUICAlgoConvProps.v proves (O13), the same absorption for a
    whole [red_typed] sequence, on one side at a time.  This is the two sided
    one step form, and it is cheaper: a [red_typed] sequence carries a typing
    witness at every term it passes through, so (O13) has to be handed one,
    whereas here the typing of the reduct comes from the derivation being
    prepended to and only the source has to be typed.  Nothing is composed,
    so no transitivity and no confluence enter. *)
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

(** The syntactic identity eta expansion turns on: applying a term lifted over
    one binder to [tRel 0] undoes the lift.  [subst_rel0_lift_id] of
    PCUICSpine.v is the same statement, but that file is not in this build;
    the proof here is the sigma calculus lemma [subst_reli_lift_id] of
    PCUICSigmaCalculus.v at [i = n = 0], followed by [lift0_id]. *)
Lemma subst_rel0_lift_id (M : term) : (lift 1 1 M) {0 := tRel 0} = M.
Proof using Type.
  unfold subst1.
  change 1 with (S 0) at 2.
  rewrite (subst_reli_lift_id 0 0 M (le_n 0)).
  apply lift0_id.
Qed.

(** An eta expansion is a BETA REDEX, and the previous identity says the redex
    contracts back to the term that was expanded. *)
Lemma eta_beta_step {Γ na ty M} :
  Σ ;;; Γ |- tApp (lift0 1 (tLambda na ty M)) (tRel 0) ⇝w M.
Proof using Type.
  pose proof (h := wh_beta Σ Γ na (lift0 1 ty) (lift 1 1 M) (tRel 0)).
  rewrite subst_rel0_lift_id in h. exact h.
Qed.

(** [cumul_Lambda], goal 10.  The conclusion is at a PRODUCT type, where the
    algorithm's only rule is [cd_eta_fun], and that rule fits: its two
    subjects are the two lambdas, which are already weak head normal forms,
    so the three reductions of [cc_red] are reflexivities.  Its premise
    compares the two eta expansions at the codomain, and both of those are
    beta redexes contracting to the two subjects of the induction hypothesis,
    so [cc_red_prepend] closes it with one step on each side.  The
    specification rule's binder judgement is pinned at the sort [s], which
    [cd_eta_fun] does not ask for, so [lift_sorting_forget_univ] drops it. *)
Lemma complete_Lambda {Γ pb na na' ty ty' codom s t t'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na ty s) ->
  Σ ;;; Γ ⊢ ty ≤S[Conv] ty' : tSort s ->
  Σ ;;; Γ ⊢ ty ≤A[Conv] ty' : tSort s ->
  Σ ;;; Γ ,, vass na ty ⊢ t ≤S[Conv] t' : codom ->
  Σ ;;; Γ ,, vass na ty ⊢ t ≤A[Conv] t' : codom ->
  Σ ;;; Γ ⊢ tLambda na ty t ≤A[pb] tLambda na' ty' t' : tProd na ty codom.
Proof using wfΣ hO2 hSpecTyped hValid.
  intros hna hj htyS htyA htS htA.
  destruct (hSpecTyped _ _ _ _ _ htS) as [htt htt'].
  pose proof (wfΓ' := typing_wf_local htt).
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Lambda typing Σ Γ pb na na' ty ty' codom s t t'
                 hna hj htyS htS)) as [hL hL'].
  destruct (hValid _ _ _ hL) as (sp & hP).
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

(** [whred1_algo] of section 1, MIRRORED.  Not a corollary of it and not an
    appeal to symmetry: the proof is again that the two ends of a step share a
    weak head normal form, and [cc_red] is free to send the left side and the
    right side to it in either order.  It is what lets the type of a
    comparison be stepped as well as its two subjects. *)
Lemma whred1_algo_sym {Γ t v A s} :
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ |- t : A ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ ⊢ v ≤A[Conv] t : A.
Proof using wfΣ hSR hO2 hWhnfOf.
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
  - apply cd_Refl. exact (red_typed_target _ _ _ _ _ _ rv).
Qed.

(** [cc_red_prepend] for the TYPE rather than for the two subjects.  This one
    is NOT a matter of prepending a step to the derivation's own type
    reduction: that reduction is indexed at the sort the reduct is typed at,
    and the sort the source is typed at is a different variable.  So the step
    is absorbed the other way, by (O4): the type before the step and the type
    after it are convertible, by the mirrored strategy step above, and (O6)
    turns that conversion into the cumulativity (O4) consumes. *)
Lemma cc_red_type_prepend {Γ pb t u A A1 s} :
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ |- A ⇝w A1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ hSR hO2 hO4 hWhnfOf.
  intros hA st h.
  assert (hS : Σ ;;; Γ |- tSort s : tSort (Sort.super s))
    by (apply type_Sort; [exact (typing_wf_local hA)|exact (typing_wf_sort wfΣ hA)]).
  eapply hO4; [exact h|exact hA|].
  exact (hO6 Σ Γ A1 A (tSort s) (whred1_algo_sym hS hA st)).
Qed.

(** The substitution congruence at a LET binding, and the ONE thing goal 12 is
    missing.  Everything else about [cumul_LetIn] is discharged below: both
    subjects zeta step and so does the conclusion type, and the two lemmas
    above absorb all three steps.  What is left is that the induction
    hypothesis compares [u] and [u'] in [Γ ,, vdef na t ty] while the goal
    compares [u {0 := t}] with [u' {0 := t'}] in [Γ].

    NOT proved, and not provable by induction on the algorithmic derivation.
    Conversion/PCUICAlgoConvSubst.v settles that in its header: weak head
    normal forms are not stable under substitution, so every rule of
    [conv_whnf] carrying a normal form premise is unreplayable, and the two
    neutral judgements are not even stable AS STATEMENTS.  That file obtains
    the algorithmic congruence only by routing through the declarative one and
    back, and the way back is (O8), which is what this file is proving.  Its
    declarative counterpart, [cumulSpec0_subst0], is proved there outright, so
    this statement is a consequence of (O9) and not an independent axiom.

    Tied to the rule's data, as rule 2 of this development demands: each of
    [Γ], [na], [t], [t'], [ty], [codom], [u] and [u'] occurs in a premise, so
    the refutation that caught [hProjTy] and [hProjTypes], a variable
    universally quantified but occurring only in the conclusion, has nothing
    to attack.  Two instantiations were tried against it and neither refutes
    it: at [t' := t] and [u' := u] the conclusion is reflexivity at
    [u {0 := t}], which [complete_Refl] proves; at [u := tRel 0],
    [u' := tRel 0] and [codom := lift0 1 ty] the conclusion is the premise
    [Σ ;;; Γ ⊢ t ≤A[Conv] t' : ty] back again.  The conclusion is also well
    typed on the right, which is the other way a statement of this shape goes
    wrong: [u'] is typed at [codom] in [Γ ,, vdef na t ty] and [t'] is only
    CONVERTIBLE to [t], but conversion of contexts types [u'] in
    [Γ ,, vdef na t' ty] as well, so [u' {0 := t'}] is typed at
    [codom {0 := t'}], which is convertible to the index above. *)
Definition ConvCheckSubstLetStatement : Type :=
  forall Γ na t t' ty codom u u',
    Σ ;;; Γ |- t : ty -> Σ ;;; Γ |- t' : ty ->
    Σ ;;; Γ ,, vdef na t ty |- u : codom ->
    Σ ;;; Γ ,, vdef na t ty |- u' : codom ->
    Σ ;;; Γ ⊢ t ≤A[Conv] t' : ty ->
    Σ ;;; Γ ,, vdef na t ty ⊢ u ≤A[Conv] u' : codom ->
    Σ ;;; Γ ⊢ u {0 := t} ≤A[Conv] u' {0 := t'} : codom {0 := t}.

(** [cumul_LetIn], goal 12, modulo that one statement.  The conclusion type
    [tLetIn na t ty codom] is itself a zeta redex, so the type is stepped by
    [cc_red_type_prepend] before the two subjects are stepped by
    [cc_red_prepend]; the two subjects are then retyped at the stepped type,
    which is [retype_along_red] along the one step sequence.  As in
    [complete_step], the induction hypothesis is at [Conv] and the conclusion
    at [pb], and (O6) covers the difference. *)
Lemma complete_LetIn (hLetSubst : ConvCheckSubstLetStatement)
  {Γ pb na na' t t' ty ty' codom s u u'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ
    (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
  Σ ;;; Γ ⊢ t ≤S[Conv] t' : ty ->
  Σ ;;; Γ ⊢ t ≤A[Conv] t' : ty ->
  Σ ;;; Γ ⊢ ty ≤S[Conv] ty' : tSort s ->
  Σ ;;; Γ ⊢ ty ≤A[Conv] ty' : tSort s ->
  Σ ;;; Γ ,, vdef na t ty ⊢ u ≤S[Conv] u' : codom ->
  Σ ;;; Γ ,, vdef na t ty ⊢ u ≤A[Conv] u' : codom ->
  Σ ;;; Γ ⊢ tLetIn na t ty u ≤A[pb] tLetIn na' t' ty' u' : tLetIn na t ty codom.
Proof using wfΣ hSR hO2 hO4 hWhnfOf hSpecTyped hValid.
  intros hna hj htS htA htyS htyA huS huA.
  destruct (hSpecTyped _ _ _ _ _ htS) as [htt htt'].
  destruct (hSpecTyped _ _ _ _ _ huS) as [huu huu'].
  destruct (hSpecTyped _ _ _ _ _
              (cumul_LetIn typing Σ Γ pb na na' t t' ty ty' codom s u u'
                 hna hj htS htyS huS)) as [hLet hLet'].
  destruct (hValid _ _ _ hLet) as (sl & hT).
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

(* ========================================================================== *)
(** * 4. Transitivity: the strategy replaces confluence                       *)
(*                                                                            *)
(*  Goal 1, [cumul_Trans], is the case the header of PCUICAlgoConv.v puts out *)
(*  of scope, on the grounds that transitivity of the algorithmic relation    *)
(*  needs confluence of [red1] and so Newman's lemma.  That is true of an     *)
(*  algorithm whose reduction is an arbitrary [red1].  It is NOT true here,   *)
(*  and this section is the reason the deterministic strategy was worth       *)
(*  having.                                                                   *)
(*                                                                            *)
(*  [cc_red] is the only rule of the checking layer, so two composable        *)
(*  derivations both reduce the SAME type and the SAME middle term to weak    *)
(*  head normal form.  [whnf_unique], which rests on [whred1_det] alone,      *)
(*  says those normal forms are equal.  So the two derivations meet, and      *)
(*  transitivity of the checking layer follows from transitivity at the whnf  *)
(*  layer, with no confluence and no normalisation anywhere in the argument.  *)
(* ========================================================================== *)

Definition ConvWhnfTransStatement : Type :=
  forall Γ pb t u v A,
    whnf Σ Γ A -> whnf Σ Γ t -> whnf Σ Γ u -> whnf Σ Γ v ->
    Σ ;;; Γ ⊢ t ≤D[pb] u : A -> Σ ;;; Γ ⊢ u ≤D[pb] v : A ->
    Σ ;;; Γ ⊢ t ≤D[pb] v : A.

(** Transitivity of the checking layer, from transitivity at the whnf layer.
    The whole content is the two applications of [whnf_unique]: one pins the
    type both derivations normalise to, the other pins the normal form of the
    middle term. *)
Theorem conv_check_trans (hD : ConvWhnfTransStatement) {Γ pb t u v A} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
  Σ ;;; Γ ⊢ u ≤A[pb] v : A ->
  Σ ;;; Γ ⊢ t ≤A[pb] v : A.
Proof using wfΣ hrel.
  intros h1 h2.
  depelim h1. rename B into B1, t' into tn, u' into un1, s into s1.
  depelim h2. rename B into B2, t' into un2, u' into vn, s into s2.
  (* the two derivations normalise the same type *)
  assert (eB : B1 = B2)
    by exact (whnf_unique (hrel := hrel) (red_typed_whred r) w (red_typed_whred r2) w2).
  subst B2.
  (* and the same middle term *)
  assert (eu : un1 = un2)
    by exact (whnf_unique (hrel := hrel) (red_typed_whred r1) w1 (red_typed_whred r3) w3).
  subst un2.
  eapply cc_red;
    [exact t0|exact r|exact w|exact r0|exact w0|exact r4|exact w4|].
  exact (hD _ _ _ _ _ _ w w0 w1 w4 c c0).
Qed.

(** [cumul_Trans], goal 1, is then [conv_check_trans] on the two induction
    hypotheses.  The closedness premise is not used: it is there for the
    specification's own bookkeeping. *)
Lemma complete_Trans (hD : ConvWhnfTransStatement) {Γ pb t u v A} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
  Σ ;;; Γ ⊢ u ≤A[pb] v : A ->
  Σ ;;; Γ ⊢ t ≤A[pb] v : A.
Proof using wfΣ hrel. exact (conv_check_trans hD). Qed.

(* ========================================================================== *)
(** * 5. Two neutrals, at any type                                            *)
(*                                                                            *)
(*  Six of the remaining cases ([cumul_Const], [cumul_App], [cumul_Case],     *)
(*  [cumul_Proj], [cumul_Fix], [cumul_CoFix]) build a NEUTRAL comparison and  *)
(*  then have to inject it at the type the specification rule concludes at.   *)
(*  The algorithm has three neutral injection rules, [cd_ne] at a neutral     *)
(*  type, [cd_ne_type] at a sort and [cd_ne_ind] at an applied inductive, and *)
(*  a weak head normal TYPE has exactly one more shape: a PRODUCT.  There is  *)
(*  no neutral rule there, deliberately, because at a product type the only   *)
(*  rule is [cd_eta_fun]; two neutrals of function type are compared by eta   *)
(*  expanding both and comparing the applications.                            *)
(*                                                                            *)
(*  So the whole of what those six cases share is isolated here as ONE        *)
(*  statement, and the three shapes that already have a rule are discharged.  *)
(* ========================================================================== *)

(** The product shape, which is eta.  Not proved: eta expanding a neutral at a
    function type produces a comparison at the codomain whose subjects are one
    application longer, and the recursion terminates on the remaining arity of
    the type rather than on either derivation, so it needs a measure this file
    does not have.  Every piece of the conclusion is tied to a premise (the
    two subjects to their typings and their neutrality, the type to both
    typings), so the shape of refutation that caught [hProjTy] and
    [hProjTypes], a variable quantified but occurring only in the conclusion,
    does not apply: the only such variable is the inferred type [M], and it
    occurs in the [~W] premise.

    ** Where the measure would have to come from

    [NormalizationIn] on this branch is [Acc (cored Σ Γ)] on well typed terms,
    that is STRONG normalisation of [red1], so a measure exists in principle:
    the number of products in a normal form of the type.  What is missing is a
    way to speak of THE normal form.  The development has a deterministic WEAK
    HEAD strategy and deliberately no confluence, so a term has one weak head
    normal form but no canonical full normal form, and the natural measure is
    not definable without either confluence or a deterministic full reduction.
    This appears to be the only place in the development where one of those
    two is actually needed; everywhere else, [whred1_det] and [whnf_unique]
    have been enough, including for transitivity (section 4).  Note the
    contrast with the [cumul_Ind] case at a product type, section 6, where the
    number of eta steps is the remaining arity of the inductive, a natural
    number read off the declaration, so no such measure is needed there. *)
Definition NeutralAtProdStatement : Type :=
  forall Γ pb t u na A0 B0 M,
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ |- t : tProd na A0 B0 ->
    Σ ;;; Γ |- u : tProd na A0 B0 ->
    Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ t ≤D[pb] u : tProd na A0 B0.

(** The four shapes of a weak head normal TYPE.  [whnf] has eight rules; the
    four this rules out ([tLambda], a constructor spine, a cofixpoint spine
    and a primitive) are not types, so the statement is inversion of typing at
    a sort and nothing about conversion.  It is the same species as
    [no_type_former_at_prod] and [no_junk_at_ind], which this development
    already parks. *)
Definition WhnfTypeShapeStatement : Type :=
  forall Γ A s,
    whnf Σ Γ A -> Σ ;;; Γ |- A : tSort s ->
    ((∑ s0, A = tSort s0) + (∑ na A0 B0, A = tProd na A0 B0))
    + ((∑ i univ args, A = mkApps (tInd i univ) args) + whne Σ Γ A).

(** [WhnfTypeShapeStatement] is NOT a new species of debt.
    Conversion/PCUICWhnfTypeShape.v proves it, [whnf_type_shape], from three
    narrower statements: [no_ctor_spine_type_at_sort], which (O4) already
    assumes as [hConstr] and which Conversion/PCUICTypeShape.v reduces to two
    statements about inductive arities; [no_lambda_at_sort]; and
    [no_cofix_spine_at_sort].  The last two are split there into a typing half,
    proved, and a conversion half, [no_prod_chain_to_sort] and
    [no_cofix_chain_to_sort], each saying only that no chain of [Cumul] steps
    takes the head's own type to a sort.  The primitive case needs nothing at
    all, [type_Prim] being commented out on this branch. *)
Definition whnf_type_shape_of
  (hCtor : @no_ctor_spine_type_at_sort cf Σ)
  (hLam : @no_lambda_at_sort cf Σ)
  (hCoFix : @no_cofix_spine_at_sort cf Σ) : WhnfTypeShapeStatement
  := @whnf_type_shape cf Σ wfΣ hCtor hLam hCoFix.

(** Two neutrals with a neutral comparison are comparable at ANY well formed
    type.  Three of the four shapes are one of the algorithm's own rules; the
    fourth is eta. *)
Theorem neutral_at_any_type
  (hProdNe : NeutralAtProdStatement) (hShape : WhnfTypeShapeStatement)
  {Γ pb t u A M s} :
  whnf Σ Γ A -> Σ ;;; Γ |- A : tSort s ->
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
  Σ ;;; Γ ⊢ t ≤D[pb] u : A.
Proof using Type.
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
  (hProdNe : NeutralAtProdStatement) (hShape : WhnfTypeShapeStatement)
  {Γ pb t u A M} :
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ hSR hO2 hWhnfOf hValid.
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
  - exact (neutral_at_any_type hProdNe hShape wB
             (red_typed_target _ _ _ _ _ _ rA) wt wu htB huB hne).
Qed.

(** Packaging: a neutral comparison, whose inferred type is a type, injected
    at whatever type the two subjects have.  This is the interface the six
    neutral cases of (O8) use. *)
Theorem ne_to_check
  (hProdNe : NeutralAtProdStatement) (hShape : WhnfTypeShapeStatement)
  {Γ pb t u M A sM} :
  Σ ;;; Γ ⊢ t ~N[Conv] u ▹ M ->
  Σ ;;; Γ |- M : tSort sM ->
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ hSR hO2 hWhnfOf hValid.
  intros hne hM wt wu ht hu.
  destruct (hWhnfOf _ _ _ hM) as (B & rM & wB).
  eapply (neutral_conv_check hProdNe hShape wt wu ht hu).
  eapply cnw_red; [exact hne|exact hM|exact rM|exact wB].
Qed.

(** [cumul_Const], goal 8, at an OPAQUE constant.  A transparent one is not a
    neutral, [wh_delta] unfolds it, so that half of the rule is a reduction
    case and not this one; see section 6. *)
Lemma complete_Const_opaque
  (hProdNe : NeutralAtProdStatement) (hShape : WhnfTypeShapeStatement)
  {Γ pb c decl u u'} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  decl.(cst_body) = None ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  Σ ;;; Γ ⊢ tConst c u ≤A[pb] tConst c u' : decl.(cst_type)@[u].
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  intros hwf hd hb hc hc' hcmp.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Const typing Σ Γ pb c decl u u' hwf hd hc hc' hcmp))
    as [ht hu].
  destruct (hValid _ _ _ ht) as (sM & hM).
  eapply (ne_to_check hProdNe hShape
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
  (hProdNe : NeutralAtProdStatement) (hShape : WhnfTypeShapeStatement)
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
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
  intros hnth hwf hg hg' ht hb ht' hb' hwfx hwfx' hcvS hcvA.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Fix typing Σ Γ pb mfix mfix' idx decl hnth hwf hg hg'
                 ht hb ht' hb' hwfx hwfx' hcvS)) as [hty hty'].
  destruct (hValid _ _ _ hty) as (sM & hM).
  eapply (ne_to_check hProdNe hShape
            (cn_Fix typing Σ Γ Conv mfix mfix' idx decl hnth hwf hg hg'
               ht hb ht' hb' hwfx hwfx' hcvA) hM).
  - exact whne_tFix_bare.
  - exact whne_tFix_bare.
  - exact hty.
  - exact hty'.
Qed.

(** [cumul_CoFix], goal 16, CLOSED, and NOT through [ne_to_check].

    This is where [cd_CoFix] earns its place.  A bare cofixpoint is a VALUE
    and not a neutral, so the route [complete_Fix] takes is closed: none of
    [cd_ne], [cd_ne_type], [cd_ne_ind] accepts a [tCoFix] subject.  Before
    [cd_CoFix] existed no rule at all related two distinct cofixpoints with
    convertible bodies, which is the gap TO_REVIEW.md section 65 records.

    With the rule the case is the shape of [complete_Construct] instead:
    normalise the type, retype both cofixpoints along that reduction, and
    apply the rule at the normal form.  The two subjects are already weak head
    normal forms, [whnf_tCoFix], so the two term reductions of [cc_red] are
    reflexivities.  The rule's last two premises are what carry the
    re-indexing from [dtype decl] to the normal form [B], and the second of
    them IS the type's own reduction read as a conversion, [whred_algo]. *)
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
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid.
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
    exact (hO6 Σ Γ _ _ _ (whred_algo hS hA (red_typed_whred rA))).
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
Proof using wfΣ hrel.
  intros st su h. depelim h.
  rename r0 into rt, r1 into ru, w0 into wt, w1 into wu.
  assert (rt1 : red_typed typing Σ Γ B t1 t').
  { depelim rt.
    - exfalso. exact (whnf_whred1 (hrel := hrel) wt st).
    - rewrite (whred1_det (hrel := hrel) st w0). exact rt. }
  assert (ru1 : red_typed typing Σ Γ B u1 u').
  { depelim ru.
    - exfalso. exact (whnf_whred1 (hrel := hrel) wu su).
    - rewrite (whred1_det (hrel := hrel) su w0). exact ru. }
  eapply cc_red; [exact t0|exact r|exact w|exact rt1|exact wt|exact ru1|exact wu|].
  exact c.
Qed.

(** One-sided strips.  [cc_red_strip] above needs both sides to step, and the
    eta case needs to walk two reduction sequences of DIFFERENT lengths, so
    each side is peeled on its own. *)
Lemma cc_red_strip_l {Γ pb t t1 u A} :
  Σ ;;; Γ |- t ⇝w t1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t1 ≤A[pb] u : A.
Proof using wfΣ hrel.
  intros st h. depelim h.
  rename r0 into rt, r1 into ru, w0 into wt, w1 into wu.
  assert (rt1 : red_typed typing Σ Γ B t1 t').
  { depelim rt.
    - exfalso. exact (whnf_whred1 (hrel := hrel) wt st).
    - rewrite (whred1_det (hrel := hrel) st w0). exact rt. }
  eapply cc_red; [exact t0|exact r|exact w|exact rt1|exact wt|exact ru|exact wu|].
  exact c.
Qed.

Lemma cc_red_strip_r {Γ pb t u u1 A} :
  Σ ;;; Γ |- u ⇝w u1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤A[pb] u1 : A.
Proof using wfΣ hrel.
  intros su h. depelim h.
  rename r0 into rt, r1 into ru, w0 into wt, w1 into wu.
  assert (ru1 : red_typed typing Σ Γ B u1 u').
  { depelim ru.
    - exfalso. exact (whnf_whred1 (hrel := hrel) wu su).
    - rewrite (whred1_det (hrel := hrel) su w0). exact ru. }
  eapply cc_red; [exact t0|exact r|exact w|exact rt|exact wt|exact ru1|exact wu|].
  exact c.
Qed.

Lemma cc_red_strip_whred_l {Γ pb t t1 u A} :
  whred (Σ := Σ) Γ t t1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t1 ≤A[pb] u : A.
Proof using wfΣ hrel.
  induction 1 as [t0|t0 w0 v0 s0 _ ih]; [exact (fun h => h)|].
  intro h. exact (ih (cc_red_strip_l s0 h)).
Qed.

Lemma cc_red_strip_whred_r {Γ pb t u u1 A} :
  whred (Σ := Σ) Γ u u1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤A[pb] u1 : A.
Proof using wfΣ hrel.
  induction 1 as [u0|u0 w0 v0 s0 _ ih]; [exact (fun h => h)|].
  intro h. exact (ih (cc_red_strip_r s0 h)).
Qed.

(** ** 5b. Eta, goal 28

    [cd_eta_fun] demands that both subjects be weak head normal forms, and
    [cumul_η_fun] carries no such premise, so the case has to normalise both
    sides and move the rule's eta premise along with them.  Moving it is what
    the one-sided strips above are for: the eta premise compares two
    APPLICATIONS of the lifted subjects, and a step of a subject becomes a
    step of the application by [wh_app], so the premise for the normal forms
    is the given premise with those steps peeled off. *)

(** One step, weakened by one assumption.  This is [whred1_rename] of
    Conversion/PCUICAlgoConvRename.v at the one renaming that matters here.
    It is the only place this file needs that file's parked hypothesis. *)
Lemma whred1_lift1 {Γ na A t v} :
  wf_local Σ Γ -> wf_local Σ (Γ ,, vass na A) ->
  closedn #|Γ| t ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ ,, vass na A |- lift0 1 t ⇝w lift0 1 v.
Proof using wfΣ hIotaIrrelRen.
  intros wf wext hcl st.
  assert (rc : ren_change (Σ := Σ) Γ (Γ ,, vass na A) (lift_renaming 1 0)).
  { exact (weakening_ren_change (Γ := Γ) (Γ' := [vass na A]) (Δ := []) wf wext). }
  rewrite !lift_rename.
  exact (whred1_rename hIotaIrrelRen rc st hcl).
Qed.

(** A whole sequence, weakened the same way.  The typing is threaded only to
    keep the closedness premise supplied at each step. *)
Lemma whred_lift1 {Γ na A T t v} :
  wf_local Σ Γ -> wf_local Σ (Γ ,, vass na A) ->
  Σ ;;; Γ |- t : T ->
  whred (Σ := Σ) Γ t v ->
  whred (Σ := Σ) (Γ ,, vass na A) (lift0 1 t) (lift0 1 v).
Proof using wfΣ hSR hIotaIrrelRen.
  intros wf wext hty h.
  induction h as [t0|t0 w0 v0 s0 _ ih] in T, hty |- *; [constructor|].
  econstructor.
  - exact (whred1_lift1 wf wext (subject_closed hty) s0).
  - exact (ih _ (hSR _ _ _ _ hty s0)).
Qed.

(** A sequence under an application, by [wh_app]. *)
Lemma whred_app_l {Γ f f' a} :
  whred (Σ := Σ) Γ f f' -> whred (Σ := Σ) Γ (tApp f a) (tApp f' a).
Proof using Type.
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
Proof using wfΣ hrel hSR hO2 hWhnfOf hValid hIotaIrrelRen.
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

(** The residue of the TRANSPARENT half of [cumul_Const]: two instantiations
    of the same constant body are convertible when the two instances are
    positionwise equal.  This is congruence of the algorithm under universe
    instance substitution, and it is not derivable from the rules here: the
    two bodies are arbitrary terms differing only in their instances, and no
    rule of [conv_whnf] relates two such terms without descending into them.

    Every variable of the conclusion is pinned by a premise: [body] by
    [cst_body], [decl] and [c] by [declared_constant], both instances by their
    consistency premises and by [cmp_universe_instance], and the type by the
    typing premise.  The refutation shape that caught [hProjTy] and
    [hProjTypes], a variable quantified but occurring only in the conclusion,
    therefore has nothing to attack.  At [u' := u] it degenerates to
    reflexivity at [body@[u]], which [complete_Refl] proves. *)
Definition ConstBodyInstanceStatement : Type :=
  forall Γ c decl u u' body,
    declared_constant Σ c decl ->
    decl.(cst_body) = Some body ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    consistent_instance_ext Σ decl.(cst_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    Σ ;;; Γ |- tConst c u : decl.(cst_type)@[u] ->
    Σ ;;; Γ ⊢ body@[u] ≤A[Conv] body@[u'] : decl.(cst_type)@[u].

(** [cumul_Const], goal 8, CLOSED, in its two halves.  An OPAQUE constant is
    neutral and goes through [ne_to_check]; a TRANSPARENT one is not, since
    [wh_delta] unfolds it, so both sides take one strategy step and
    [cc_red_prepend] reduces the case to the two instantiated bodies. *)
Lemma complete_Const
  (hProdNe : NeutralAtProdStatement) (hShape : WhnfTypeShapeStatement)
  (hInst : ConstBodyInstanceStatement)
  {Γ pb c decl u u'} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  Σ ;;; Γ ⊢ tConst c u ≤A[pb] tConst c u' : decl.(cst_type)@[u].
Proof using wfΣ hrel hSR hO2 hWhnfOf hSpecTyped hValid.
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
  - exact (complete_Const_opaque hProdNe hShape hwf hd hb hc hc' hcmp).
Qed.

(** ** 5c. Record eta, goal 29

    The residue here is the CONVERSE of (O10).  (O10) says the pairwise
    comparison of projections implies the specification's single comparison of
    two rebuilt records, and its comment in PCUICAlgoConv.v says in as many
    words: "Stated in the direction the easy direction needs; the converse is
    what the hard direction will need."  This is the hard direction, so what is
    needed is the converse, and it is stated here rather than assumed silently.

    It carries the normalisation, and it has to.  [cd_eta_record] demands both
    subjects be weak head normal forms, and the peeling of section 5b does not
    help: the two rebuilt records are CONSTRUCTOR SPINES, which are already
    weak head normal and never step, so no strategy step relates the record
    built over [t] to the one built over the normal form of [t].  Moving
    between them is a congruence, not a reduction, which is why the statement
    takes the two reductions as premises and returns the [Alli] at the normal
    forms.

    Every variable of the conclusion is pinned by a premise: [args] and [univ]
    by the two typings, [idecl] and [mdecl] by [declared_projection], and [t']
    and [u'] by the two [red_typed] premises.  The refutation shape that caught
    [hProjTy] and [hProjTypes] therefore has nothing to attack.  The length
    equation is returned rather than assumed because it is not available at
    this rule: [cumul_η_record] does not carry it, while [cd_eta_record] needs
    it, and it is a fact about the inductive's arity, not about conversion. *)
Definition EtaRecordConverseStatement : Type :=
  forall Γ t u t' u' p mdecl idecl cdecl pdecl univ args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    Σ ;;; Γ |- t : mkApps (tInd p.(proj_ind) univ) args ->
    Σ ;;; Γ |- u : mkApps (tInd p.(proj_ind) univ) args ->
    red_typed typing Σ Γ (mkApps (tInd p.(proj_ind) univ) args) t t' ->
    whnf Σ Γ t' ->
    red_typed typing Σ Γ (mkApps (tInd p.(proj_ind) univ) args) u u' ->
    whnf Σ Γ u' ->
    Σ ;;; Γ ⊢ mkApps (tConstruct p.(proj_ind) 0 univ)
                (args ++ mapi (fun i _ =>
                   tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t)
                   idecl.(ind_projs))
         ≤A[Conv] mkApps (tConstruct p.(proj_ind) 0 univ)
                (args ++ mapi (fun i _ =>
                   tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u)
                   idecl.(ind_projs))
         : mkApps (tInd p.(proj_ind) univ) args ->
    (#|args| = mdecl.(ind_npars))
    × Alli (fun i pd =>
              Σ ;;; Γ ⊢ tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t'
                   ≤A[Conv] tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u'
                   : subst0 (t' :: List.rev args) pd.(proj_type)@[univ])
           0 idecl.(ind_projs).

(** [cumul_η_record], goal 29.  The type is an applied inductive, hence
    already a weak head normal form, so [cc_red] only has to normalise the two
    subjects; the rest is the residue above and [cd_eta_record]. *)
Lemma complete_eta_record (hEtaRec : EtaRecordConverseStatement)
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

(* ========================================================================== *)
(** * 6. What (O8) still costs                                                *)
(*                                                                            *)
(*  The thirteen cases this file does not close, and the half of a            *)
(*  fourteenth, grouped by what each needs.                                   *)
(*  Goal numbers are the case numbers of [cumulSpec0_ind_all], in the order   *)
(*  the constructors of [cumulSpec0] are declared.                            *)
(*                                                                            *)
(*  - Goal 1, [cumul_Trans], is CLOSED by section 4, modulo transitivity at   *)
(*    the whnf layer alone ([ConvWhnfTransStatement]).  Confluence is not     *)
(*    needed and neither is normalisation; see the header of section 4.  What *)
(*    is left there is a mutual induction over [conv_mutrect] comparing two   *)
(*    composable whnf derivations rule by rule, which is the same shape as    *)
(*    (O4) and (O5).                                                          *)
(*                                                                            *)
(*  - Goal 2, [cumul_Sym]: (O5), which needs nothing new but is held up by    *)
(*    the note below.                                                         *)
(*                                                                            *)
(*  - Goal 6, [cumul_Construct], is CLOSED: [cd_Construct] concludes at an    *)
(*    arbitrary type read off its typing premises, exactly as the             *)
(*    specification rule does, so no analysis of the type is needed.          *)
(*                                                                            *)
(*  - Goal 5, [cumul_Ind], is closed AT A SORT, which is the only type        *)
(*    [cd_Ind] concludes at.  The other case is a type whose weak head normal *)
(*    form is a PRODUCT, that is, a partially applied inductive such as       *)
(*    [list] at [Type -> Type].  That is not a defect of [cd_Ind]: the escape *)
(*    at a product type is [cd_eta_fun], whose two subjects are required to   *)
(*    be weak head normal forms and NOT to be lambdas, precisely so that eta  *)
(*    expansion can add one argument at a time until the spine is complete    *)
(*    and [cd_Ind] applies at the sort.  What the case needs is that          *)
(*    recursion together with a termination measure for it.  Here the measure *)
(*    IS available in principle and does not need normalisation: the number   *)
(*    of eta steps is the remaining arity of the inductive, a natural number  *)
(*    read off the declaration, so this case is blocked by the spine          *)
(*    machinery rather than by termination.  Contrast                         *)
(*    [NeutralAtProdStatement] of section 5, where the type is arbitrary and  *)
(*    no such number is available; see the note there.                        *)
(*                                                                            *)
(*  - Goal 15, [cumul_Fix], is CLOSED.  It is the one congruence of this      *)
(*    group whose subject cannot be a redex: a BARE fixpoint has no           *)
(*    arguments, so the recursive one is never reached and                    *)
(*    [whne_tFix_short] or [whne_tFix_undef] always applies.  Its comparison  *)
(*    premise is a [cumul_mfixpoint] and not a comparison of a scrutinee, so  *)
(*    nothing has to be recovered at the neutral layer either.                *)
(*                                                                            *)
(*  - Goal 8, [cumul_Const], is CLOSED in both halves.  An opaque constant is *)
(*    neutral and goes through [ne_to_check]; a transparent one is not, since *)
(*    [wh_delta] unfolds it, so both sides take one strategy step and         *)
(*    [cc_red_prepend] reduces the case to the two instantiated bodies.  What *)
(*    is left there is [ConstBodyInstanceStatement], congruence of the        *)
(*    algorithm under universe instance substitution.                         *)
(*                                                                            *)
(*  - Goals 9, 13, 14, [cumul_App], [cumul_Case] and [cumul_Proj]: each has   *)
(*    a subject that CAN be a redex (an application whose head is a lambda, a *)
(*    case or a projection on a constructor spine), so each splits on whether *)
(*    the term is neutral or steps, and the stepping branch needs             *)
(*    transitivity, hence [ConvWhnfTransStatement].  The neutral branch is    *)
(*    not free either, and this is worth stating: [cn_App], [cn_Case] and     *)
(*    [cn_Proj] each want their head or scrutinee compared at the NEUTRAL     *)
(*    layer, while the induction hypothesis supplies only a CHECKING          *)
(*    comparison.  Recovering one from the other is not mere inversion:       *)
(*    a checking comparison between two neutrals can also come from           *)
(*    [cd_Refl], [cd_PI], [cd_eta_fun] or [cd_eta_record], and only the three *)
(*    [cd_ne] rules hand back a [~W].  So these three need the neutral        *)
(*    completeness of the algorithm and not just a case split.                *)
(*                                                                            *)
(*  - Goal 16, [cumul_CoFix], is CLOSED, by [complete_CoFix], and it is the   *)
(*    one case in this group that does NOT go through [ne_to_check].  A bare  *)
(*    cofixpoint is a VALUE and not a neutral, [whne] having no [tCoFix]      *)
(*    rule, so none of the three [cd_ne] rules accepts it; the case is the    *)
(*    shape of [cumul_Construct] instead, at the rule [cd_CoFix] of           *)
(*    Conversion/PCUICAlgoConv.v.  Before that rule existed, NO rule of the   *)
(*    algorithm related two distinct cofixpoints with convertible bodies, and *)
(*    the case was blocked outright; TO_REVIEW.md section 65 records the gap  *)
(*    and the design note at [cd_CoFix] records the repair.  The rule's two   *)
(*    re-indexing premises are what this case supplies: the typing of the     *)
(*    normalised type, and the type's own reduction read as a conversion by   *)
(*    [whred_algo].  No transitivity is used.                                 *)
(*                                                                            *)
(*  - Goal 10, [cumul_Lambda], is CLOSED by section 3d, and it is NOT one of  *)
(*    the six above.  Its conclusion is at a product type, where the only     *)
(*    rule of the algorithm is [cd_eta_fun], and that rule fits on the nose:  *)
(*    its two subjects are the two lambdas, which are already weak head       *)
(*    normal forms, and its premise compares the two eta expansions, which    *)
(*    are BETA REDEXES contracting to the two subjects of the induction       *)
(*    hypothesis.  One step on each side, absorbed by [cc_red_prepend],       *)
(*    closes it, so the case needs neither transitivity nor confluence.       *)
(*                                                                            *)
(*  - Goal 12, [cumul_LetIn], is closed by section 3d down to ONE hypothesis, *)
(*    [ConvCheckSubstLetStatement].  Both subjects zeta step and so does the  *)
(*    conclusion type [tLetIn na t ty codom], and [cc_red_prepend] together   *)
(*    with [cc_red_type_prepend] absorb all three steps, again with no        *)
(*    transitivity.  What is left is exactly the substitution congruence at a *)
(*    let binding: the induction hypothesis compares [u] and [u'] in          *)
(*    [Γ ,, vdef na t ty] and the goal compares [u {0 := t}] with             *)
(*    [u' {0 := t'}].  Conversion/PCUICAlgoConvSubst.v is why that is parked  *)
(*    rather than proved: the algorithmic relation admits no structural       *)
(*    substitution lemma, since weak head normal forms are not stable under   *)
(*    substitution, and the route that file takes goes through the            *)
(*    declarative relation and back, the way back being (O8) itself.  See the *)
(*    comment on the statement for the instantiations tried against it.       *)
(*                                                                            *)
(*  - Goal 21, [cumul_iota_irrel]: the one reduction rule that is NOT a       *)
(*    strategy step.  [wh_iota_irrel] fires only on a CONSTRUCTOR spine,      *)
(*    while the specification rule fires on any scrutinee of irrelevant       *)
(*    inductive type.  When the scrutinee's weak head normal form is a        *)
(*    constructor spine the two differ only in that the strategy projects out *)
(*    of the normal form and the specification out of the original scrutinee, *)
(*    which is a congruence of [iota_red] under conversion of the projection  *)
(*    list; when it is a neutral, the case is genuinely stuck and this is the *)
(*    content of the irrelevant iota rule not being a strategy step.          *)
(*                                                                            *)
(*  - Goal 28, [cumul_η_fun], is CLOSED by section 5b.  [cd_eta_fun] demands  *)
(*    both subjects be weak head normal forms and the specification rule      *)
(*    carries no such premise, so the case normalises both sides and moves    *)
(*    the rule's eta premise along with them.  Moving it is what the          *)
(*    one-sided strips are for: the premise compares two APPLICATIONS of the  *)
(*    lifted subjects, a step of a subject becomes a step of the application  *)
(*    by [wh_app], and the premise for the normal forms is the given premise  *)
(*    with those steps peeled off.  No transitivity is used.                  *)
(*                                                                            *)
(*  - Goal 29, [cumul_η_record], is CLOSED by section 5c, down to the         *)
(*    CONVERSE of (O10), which (O10)'s own comment already names as what the  *)
(*    hard direction will need.  The residue carries the normalisation, and   *)
(*    it has to: the two rebuilt records are constructor spines, already weak *)
(*    head normal and never stepping, so the peeling of section 5b cannot     *)
(*    move between the record built over a subject and the one built over its *)
(*    normal form.  That passage is a congruence, not a reduction.            *)
(*                                                                            *)
(*  - The superseded note, kept for the record: [cd_eta_fun] needs            *)
(*    both sides in weak head normal form, which [cumul_η_fun] does not       *)
(*    carry, so the case has to normalise first and then relate the two eta   *)
(*    expansions, which needs transitivity.  [cd_eta_record] is (O10), which  *)
(*    is proved, modulo the same normalisation.                               *)
(*                                                                            *)
(*  ** A dependency to untangle before the induction is assembled             *)
(*                                                                            *)
(*  (O5) as it now stands assumes [hO8Ty], which is (O8) restricted to two    *)
(*  types compared at a sort, and goal 2 of this induction needs (O5).  As    *)
(*  stated the two are mutually dependent, since [hO8Ty] is quantified over   *)
(*  all derivations rather than over smaller ones.  It is not obviously       *)
(*  vicious: the reference stratifies type conversion below term conversion,  *)
(*  and an induction on the specification derivation would let (O5) appeal to *)
(*  (O8) at a strictly smaller derivation.  But the stratification has to be  *)
(*  made explicit before goal 2 can be closed, and it is recorded here rather *)
(*  than discovered later.                                                    *)
(* ========================================================================== *)

End Completeness.
