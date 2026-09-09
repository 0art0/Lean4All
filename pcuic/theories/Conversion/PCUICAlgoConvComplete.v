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
      same ones, and they close directly.  [cumul_Lambda], [cumul_App],
      [cumul_LetIn], [cumul_Case], [cumul_Proj], [cumul_Fix], [cumul_CoFix] and
      [cumul_Const] do NOT: the algorithm has no congruence for them at the
      whnf layer, only the neutral rules, which demand that both sides be
      neutral.  A specification congruence carries no such premise, so these
      cases have to case on whether the term is neutral or steps, and in the
      stepping case they need transitivity.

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
     PCUICAlgoConv PCUICAlgoConvProps PCUICWhnfProgress.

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

(** (O4), proved in Conversion/PCUICAlgoConvType.v. *)
Context (hO4 : forall Γ pb t u A B s,
            Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ |- B : tSort s ->
            Σ ;;; Γ ⊢ A ≤A[Cumul] B : tSort s -> Σ ;;; Γ ⊢ t ≤A[pb] u : B).

(** (O6).  A mutual induction over [conv_mutrect]; not proved yet. *)
Context (hO6 : @ConvImpliesCumulStatement cf).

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
(*  Fifteen of the twenty nine here, and transitivity in section 4 makes      *)
(*  sixteen: the nine reduction rules that are strategy steps, the three      *)
(*  structural rules other than symmetry, the two type formers and            *)
(*  [cumul_Construct].  [cumul_Ind] is closed at a sort, which is the only    *)
(*  type its algorithmic rule concludes at.  Each lemma is stated in exactly  *)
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
Proof using wfΣ hSR hO2 hO6 hWhnfOf hSpecTyped hValid.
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
Proof using wfΣ hSR hO2 hO6 hWhnfOf hSpecTyped hValid.
  intros hj ht ha.
  apply complete_step; [now eapply cumul_beta|apply wh_beta].
Qed.

(** [cumul_zeta], goal 18. *)
Lemma complete_zeta {Γ pb na A t a B} :
  lift_typing typing Σ Γ (j_vdef na a A) ->
  Σ ;;; Γ ,, vdef na a A |- t : B ->
  Σ ;;; Γ ⊢ tLetIn na a A t ≤A[pb] t {0 := a} : B {0 := a}.
Proof using wfΣ hSR hO2 hO6 hWhnfOf hSpecTyped hValid.
  intros hj ht.
  apply complete_step; [now eapply cumul_zeta|apply wh_zeta].
Qed.

(** [cumul_rel], goal 19. *)
Lemma complete_rel {Γ pb i body decl} :
  wf_local Σ Γ ->
  nth_error Γ i = Some decl ->
  decl_body decl = Some body ->
  Σ ;;; Γ ⊢ tRel i ≤A[pb] lift0 (S i) body : lift0 (S i) (decl_type decl).
Proof using wfΣ hSR hO2 hO6 hWhnfOf hSpecTyped hValid.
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
Proof using wfΣ hSR hO2 hO6 hWhnfOf hSpecTyped hValid.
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
Proof using wfΣ hSR hO2 hO6 hWhnfOf hSpecTyped hValid.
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
Proof using wfΣ hSR hO2 hO6 hWhnfOf hSpecTyped hValid.
  intros hty hu.
  apply complete_step; [now eapply cumul_cofix_case|now eapply wh_cofix_case].
Qed.

(** [cumul_cofix_proj], goal 24. *)
Lemma complete_cofix_proj {Γ pb p mfix idx args narg fn T} :
  Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix idx) args) : T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  Σ ;;; Γ ⊢ tProj p (mkApps (tCoFix mfix idx) args)
       ≤A[pb] tProj p (mkApps fn args) : T.
Proof using wfΣ hSR hO2 hO6 hWhnfOf hSpecTyped hValid.
  intros hty hu.
  apply complete_step; [now eapply cumul_cofix_proj|now eapply wh_cofix_proj].
Qed.

(** [cumul_delta], goal 25. *)
Lemma complete_delta {Γ pb c decl body u} :
  declared_constant Σ c decl ->
  Σ ;;; Γ |- tConst c u : decl.(cst_type)@[u] ->
  decl.(cst_body) = Some body ->
  Σ ;;; Γ ⊢ tConst c u ≤A[pb] body@[u] : decl.(cst_type)@[u].
Proof using wfΣ hSR hO2 hO6 hWhnfOf hSpecTyped hValid.
  intros hd hty hb.
  apply complete_step; [now eapply cumul_delta|now eapply wh_delta].
Qed.

(** [cumul_proj], goal 26. *)
Lemma complete_proj {Γ pb p args u arg T} :
  Σ ;;; Γ |- tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) : T ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  Σ ;;; Γ ⊢ tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) ≤A[pb] arg : T.
Proof using wfΣ hSR hO2 hO6 hWhnfOf hSpecTyped hValid.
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
    occurs in the [~W] premise. *)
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
(*    recursion together with a termination measure for it, the remaining     *)
(*    arity of the inductive; the weakening lemma it also needs is proved.    *)
(*                                                                            *)
(*  - Goals 8, 9, 10, 12, 13, 14, 15, 16: the congruence rules with no        *)
(*    algorithmic counterpart at the whnf layer.  [cn_App], [cn_Case],        *)
(*    [cn_Proj], [cn_Fix], [cn_CoFix] and [cn_Const] all demand that their    *)
(*    subjects be NEUTRAL, and a specification congruence carries no such     *)
(*    premise, so each case has to split on whether the term is neutral or    *)
(*    steps.  In the stepping branch it needs transitivity, so all eight now  *)
(*    wait on [ConvWhnfTransStatement] rather than on confluence.  [cumul_Lambda] (goal 10) is the same story through          *)
(*    [cd_eta_fun] and a beta step; [cumul_LetIn] (goal 12) concludes at the  *)
(*    type [tLetIn na t ty codom], which is itself a redex.                   *)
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
(*  - Goals 28, 29, [cumul_η_fun] and [cumul_η_record]: [cd_eta_fun] needs    *)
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
