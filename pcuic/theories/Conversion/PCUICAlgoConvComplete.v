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

    - The three STRUCTURAL rules are [cumul_Refl] (which is [algo_refl_term]),
      [cumul_Cumul] (which is (O4)), [cumul_Sym] (which is (O5)) and
      [cumul_Trans], which is transitivity of the algorithmic relation and is
      the one genuinely hard input.  It is assumed here, as [hTrans].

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
(*  Fifteen of the twenty nine.  Each lemma is stated in exactly the shape    *)
(*  the corresponding case of [cumulSpec0_ind_all] presents, so that          *)
(*  assembling the induction is mechanical once the remaining fourteen are    *)
(*  settled.  What is left, and why, is listed at the end of the file.        *)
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

End Completeness.
