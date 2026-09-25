(* Distributed under the terms of the MIT license. *)
(** Endpoint typing for every conversion derivation.

    One lemma per rule of [cumulSpec0]: it takes the rule's own premises,
    together with the endpoint typings of its recursive premises, and returns
    the endpoint typings of its conclusion.  [cumul_typing] is then the
    induction that chains them, through [cumulSpec0_ind_all].

    The point of the exercise is that an annotated node carries every variable
    its rule speaks about, so a case should build its endpoint typings out of
    the premises it already has, with no input from normalization.  The imports
    are therefore kept to what the port has reached, and grown only when a case
    demands it.

    WHAT IS HERE AND WHAT IS NOT.  The structural rules, proof irrelevance, the
    two eta rules, the cofix-under-case rule and the sort rule are proved
    outright, and so is the redex of every computation rule, which is the LEFT
    endpoint of those rules.  The remaining cases are the RIGHT endpoints of the
    congruences and the REDUCTS of the computation rules; [ept_App] below is the
    archetype of the first kind and shows exactly what they need, as explicit
    hypotheses of its own statement.  Those hypotheses are theorems of files the
    port has not reached; they are NOT assumptions of this development, and each
    is to be DISCHARGED at its call site once the file proving it compiles, not
    left as a premise.  [cumul_typing] is deliberately not stated yet, so that
    nothing here claims to be closed. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICEquality PCUICCases PCUICCumulativitySpec PCUICTyping PCUICCumulSize.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(** Two universe facts about [Sort.super].  They are local copies: the tree
    proves them in PCUICWfUniverses.v and PCUICCumulTypingCore.v, both far
    downstream of this file, and they are two lines of pure universe
    bookkeeping.  PCUICUnivInstanceCongr.v already keeps a copy of the second
    for the same reason. *)
Lemma wf_sort_super' {cf} {Σ : global_env_ext} {u} :
  wf_sort Σ u -> wf_sort Σ (Sort.super u).
Proof.
  destruct u; cbn.
  1:intros _ l hin%LevelExprSet.singleton_spec; subst l;
    apply global_ext_levels_InSet.
  intros Hl l hin.
  eapply Universes.spec_map_succ in hin as [x' [int ->]].
  simpl. now specialize (Hl _ int).
Qed.

Lemma compare_sort_super' {cf} {Σ : global_env_ext} {s s'} :
  compare_sort Σ Conv s s' -> compare_sort Σ Conv (Sort.super s) (Sort.super s').
Proof.
  intro h. apply leq_sort_antisym; apply leq_sort_super, eq_leq_sort;
    [exact h|now symmetry].
Qed.

Section EndpointTyping.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Definition ept Γ t u A := (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).

(* ========================================================================= *)
(** ** The structural rules                                                  *)
(* ========================================================================= *)

Lemma ept_Trans {Γ t u v A} : ept Γ t u A -> ept Γ u v A -> ept Γ t v A.
Proof using Type. intros [ht _] [_ hv]. exact (ht, hv). Qed.

Lemma ept_Sym {Γ t u A} : ept Γ t u A -> ept Γ u t A.
Proof using Type. intros [ht hu]. exact (hu, ht). Qed.

Lemma ept_Refl {Γ t A} : Σ ;;; Γ |- t : A -> ept Γ t t A.
Proof using Type. intro h. exact (h, h). Qed.

Lemma ept_Cumul {Γ t u A B s} :
  ept Γ t u A ->
  Σ ;;; Γ |- B : tSort s ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
  ept Γ t u B.
Proof using Type.
  intros [ht hu] hB hAB.
  split; (eapply type_Cumul; [eassumption|exact hB|exact hAB]).
Qed.

(* ========================================================================= *)
(** ** The rules that carry both endpoints outright                          *)
(*                                                                           *)
(*  Proof irrelevance and the two eta rules relate two terms already typed at *)
(*  the conclusion's type, and [cumul_cofix_case] carries the typing of the   *)
(*  reduct beside that of the redex.  Nothing is left to do in these cases,   *)
(*  which is what the criterion for the annotation was meant to achieve.      *)
(* ========================================================================= *)

Lemma ept_PI {Γ t u A} :
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A -> ept Γ t u A.
Proof using Type. intros ht hu. exact (ht, hu). Qed.

Lemma ept_η_fun {Γ na t u A B sA sB} :
  Σ ;;; Γ |- t : tProd na sA sB A B ->
  Σ ;;; Γ |- u : tProd na sA sB A B ->
  ept Γ t u (tProd na sA sB A B).
Proof using Type. intros ht hu. exact (ht, hu). Qed.

Lemma ept_η_record {Γ t u ind univ args} :
  Σ ;;; Γ |- t : tInd ind univ args ->
  Σ ;;; Γ |- u : tInd ind univ args ->
  ept Γ t u (tInd ind univ args).
Proof using Type. intros ht hu. exact (ht, hu). Qed.

Lemma ept_cofix_case {Γ ip p mfix idx args fn brs T} :
  Σ ;;; Γ |- tCase ip p (mkApps (tCoFix mfix idx) args) brs : T ->
  Σ ;;; Γ |- tCase ip p (mkApps fn args) brs : T ->
  ept Γ (tCase ip p (mkApps (tCoFix mfix idx) args) brs)
        (tCase ip p (mkApps fn args) brs) T.
Proof using Type. intros h1 h2. exact (h1, h2). Qed.

(* ========================================================================= *)
(** ** Sorts                                                                 *)
(*                                                                           *)
(*  [cumul_Sort] concludes at [tSort (Sort.super s')], the RIGHT sort's       *)
(*  successor, so it is the LEFT endpoint that has to move: [type_Sort]      *)
(*  gives it at [tSort (Sort.super s)].                                      *)
(* ========================================================================= *)

Lemma ept_Sort {Γ s s'} :
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' ->
  compare_sort Σ Conv s s' ->
  ept Γ (tSort s) (tSort s') (tSort (Sort.super s')).
Proof using Type.
  intros hΓ hs hs' hss'.
  split; [|now apply type_Sort].
  eapply type_Cumul with (A := tSort (Sort.super s))
                         (s := Sort.super (Sort.super s')).
  - now apply type_Sort.
  - apply type_Sort; [exact hΓ|now apply wf_sort_super'].
  - apply cumul_Sort; [exact hΓ|now apply wf_sort_super'
                      |now apply wf_sort_super'|now apply compare_sort_super'].
Qed.

(* ========================================================================= *)
(** ** The redex of every reduction rule                                     *)
(*                                                                           *)
(*  These are the LEFT endpoints of the computation rules.  Each is the       *)
(*  corresponding [type_*] rule applied to premises the rule already carries, *)
(*  which is the annotation's payoff: no inversion and no injectivity.        *)
(* ========================================================================= *)

Lemma typing_beta_redex {Γ na A t a B sA sB} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ;;; Γ ,, vass na sA A |- B : tSort sB ->
  Σ ;;; Γ ,, vass na sA A |- t : B ->
  Σ ;;; Γ |- a : A ->
  Σ ;;; Γ |- tApp na sA sB A B (tLambda na sA sB A B t) a : B {0 := a}.
Proof using Type.
  intros hj hB ht ha.
  eapply type_App; [exact (unlift_TypUniv hj)|exact hB| |exact ha].
  now eapply type_Lambda.
Qed.

Lemma typing_zeta_redex {Γ na A t a B sA sB} :
  lift_typing typing Σ Γ (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  Σ ;;; Γ ,, vdef na sA a A |- t : B ->
  Σ ;;; Γ ,, vdef na sA a A |- B : tSort sB ->
  Σ ;;; Γ |- tLetIn na sA a A t B : B {0 := a}.
Proof using Type. intros hj ht hB. now eapply type_LetIn. Qed.

Lemma typing_rel_redex {Γ i decl} :
  wf_local Σ Γ ->
  nth_error Γ i = Some decl ->
  Σ ;;; Γ |- tRel i : lift0 (S i) decl.(decl_type).
Proof using Type. intros hΓ hnth. now eapply type_Rel. Qed.

(** The redex of either iota rule is a [tCase], and [type_Case] takes exactly
    the premises the rule carries; the scrutinee's typing is one of them. *)
Lemma typing_case_redex {Γ ci p c brs indices ps mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := case_motive predctx p in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    mdecl idecl ptm brs ->
  Σ ;;; Γ |- tCase ci p c brs : case_type predctx p indices c.
Proof using Type.
  intros predctx ptm hdecl hret hc hside hbrty. now eapply type_Case.
Qed.

(* ========================================================================= *)
(** ** The congruences                                                       *)
(*                                                                           *)
(*  Each one types its LEFT endpoint by the corresponding [type_*] rule, out  *)
(*  of the premises the rule carries, and that half needs nothing at all.    *)
(*  The RIGHT endpoint needs three facts, and they are hypotheses of the      *)
(*  lemma so that what the case needs is visible in its statement:            *)
(*                                                                           *)
(*    [hconv]  context conversion for typing, which moves the codomain from   *)
(*             the left domain to the right one                               *)
(*    [hsubst] substitution for typing, which sorts the conclusion's type     *)
(*    [hscong] substitution congruence for [cumulSpec0], which converts the   *)
(*             right endpoint's own type to the conclusion's                  *)
(*                                                                           *)
(*  They are theorems of Typing/PCUICContextConversionTyp.v,                 *)
(*  PCUICSubstitution.v and Typing/PCUICSubstCongr.v.  Nothing else is        *)
(*  needed, and in particular nothing from normalization.                     *)
(* ========================================================================= *)

Section AppCongruence.
  Context (hconv : forall Δ na s A A' B T,
              Σ ;;; Δ ,, vass na s A |- B : T ->
              Σ ;;; Δ |- A' : tSort s ->
              cumulSpec0 typing Σ Δ Conv A A' (tSort s) ->
              Σ ;;; Δ ,, vass na s A' |- B : T).
  Context (hsubst : forall Δ na s A B sB a,
              Σ ;;; Δ ,, vass na s A |- B : tSort sB ->
              Σ ;;; Δ |- a : A ->
              Σ ;;; Δ |- B {0 := a} : tSort sB).
  Context (hscong : forall Δ na s A B B' sB a a',
              cumulSpec0 typing Σ (Δ ,, vass na s A) Conv B B' (tSort sB) ->
              cumulSpec0 typing Σ Δ Conv a a' A ->
              cumulSpec0 typing Σ Δ Conv (B {0 := a}) (B' {0 := a'}) (tSort sB)).

  (** [hj] is the binder's judgement, which [cumul_App] carries as its two
      sibling congruences [cumul_Prod] and [cumul_Lambda] do.  [type_App] does
      not need the binder's relevance, which is why the typing rule has no such
      premise, but sorting the RIGHT node's product by [type_Prod] does need it,
      and [wf_local] stores a declaration's sort existentially, so it cannot be
      read back off the context.  The alternative would have been to sort the
      left product by validity and invert it. *)
  Lemma ept_App {Γ na t t' u u' A A' B B' sA sB} :
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
    ept Γ A A' (tSort sA) ->
    cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
    ept (Γ ,, vass na sA A) B B' (tSort sB) ->
    ept Γ t t' (tProd na sA sB A B) ->
    cumulSpec0 typing Σ Γ Conv u u' A ->
    ept Γ u u' A ->
    ept Γ (tApp na sA sB A B t u) (tApp na sA sB A' B' t' u') (B {0 := u}).
  Proof using Σ hconv hsubst hscong.
    intros hj cA [hA hA'] cB [hB hB'] [ht ht'] cu [hu hu'].
    (* The left endpoint is [type_App] on the left halves, and nothing else. *)
    split; [now eapply type_App|].
    (* The binder's judgement at the RIGHT domain, which is [hj] with its type
       replaced and its relevance kept. *)
    assert (hj' : lift_typing typing Σ Γ (j_vass_s na A' sA)).
    { destruct hj as [htm (s0 & hA0 & e & hrel)]. cbn in e. subst s0.
      exact (htm, (sA; (hA', (conj eq_refl hrel)))). }
    (* The right node carries [A'] and [B'], so [type_App] on it asks for the
       codomain in the RIGHT domain's context.  That is the one place a
       congruence needs context conversion. *)
    assert (hB'' : Σ ;;; Γ ,, vass na sA A' |- B' : tSort sB)
      by exact (hconv _ _ _ _ _ _ _ hB' hA' cA).
    assert (hu'' : Σ ;;; Γ |- u' : A')
      by (eapply type_Cumul; [exact hu'|exact hA'|exact cA]).
    assert (ht'' : Σ ;;; Γ |- t' : tProd na sA sB A' B').
    { eapply type_Cumul; [exact ht'| |].
      - eapply type_Prod; [exact hj'|exact hB''].
      - eapply cumul_Prod; [reflexivity|exact hj|exact cA|exact cB]. }
    eapply type_Cumul.
    - eapply type_App; [exact hA'|exact hB''|exact ht''|exact hu''].
    - exact (hsubst _ _ _ _ _ _ _ hB hu).
    - eapply cumul_Sym. exact (hscong _ _ _ _ _ _ _ _ _ cB cu).
  Qed.
End AppCongruence.

End EndpointTyping.
