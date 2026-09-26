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
    endpoint of those rules.  Of the reducts, beta, zeta and a let-bound
    variable are proved outright as well: their reduct is a substitution or a
    lifting of premises the rule already carries, so [substitution0],
    [substitution] at a one-entry [subslet] and weakening discharge them.

    SIX of the eight congruences are proved outright as well, and none of them
    is a hypothesis any more: the file has moved to just after
    [Typing/PCUICSubstCongr.v], so the three inputs the measurement identified
    are DISCHARGED here.  Context conversion for typing is [ept_dom_conv],
    substitution for typing is [PCUICSubstitution.substitution0], and
    substitution congruence for [cumulSpec0] at one hole is [ept_subst0_cong].
    The three binder congruences [ept_App], [ept_Prod] and [ept_Lambda] rest on
    those; [ept_LetIn] cannot, for the reason its own comment gives, and goes
    through [PCUICSubstCongr.typing_subst_congr_list2] at a one-entry
    [conv_subslet2]; [ept_Fix] and [ept_CoFix] mirror their typing rules on both
    mfixpoints and need only the sort [on_def_type] now records.

    STILL TO WRITE.  Two groups, and each is held up by one thing.

    [cumul_Const], [cumul_Ind] and [cumul_Construct] relate two UNIVERSE
    INSTANCES of the same declaration, and their conclusion is at the LEFT
    instance, so the right endpoint's declared type has to travel from [u'] to
    [u].  That is [Typing/PCUICUnivInstanceCongr.typing_univ_instance_congr_decl],
    which the port has not reached; it is the only thing those three need, and
    nothing in the block replaces it.

    [cumul_Case] and [cumul_Proj], and the REDUCT of each computation rule, are
    the cases the annotation does not give for free: the rule hands over the
    scrutinee's typing and the reduct is a substitution along it.  Those are the
    obligations [PCUICOpenStatementsCore.v] already names.

    [cumul_typing] is therefore still not stated, so that nothing here claims to
    be closed. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICEquality PCUICCases PCUICCumulativitySpec PCUICTyping PCUICCumulSize
  PCUICClosed PCUICOnFreeVars PCUICClosedConv PCUICClosedTyp
  PCUICSubslet PCUICSubstitution PCUICWeakeningTyp
  PCUICContextConversionTyp PCUICSubstCongr.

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
  eapply type_App; [exact hj|exact hB| |exact ha].
  now eapply type_Lambda.
Qed.

Lemma typing_zeta_redex {Γ na A t a B sA sB} :
  lift_typing typing Σ Γ (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  Σ ;;; Γ ,, vdef na sA a A |- t : B ->
  Σ ;;; Γ ,, vdef na sA a A |- B : tSort sB ->
  Σ ;;; Γ |- tLetIn na sA a A t B : B {0 := a}.
Proof using Type. intros hj ht hB. eapply type_LetIn; eassumption. Qed.

Lemma typing_rel_redex {Γ i decl} :
  wf_local Σ Γ ->
  nth_error Γ i = Some decl ->
  Σ ;;; Γ |- tRel i : lift0 (S i) decl.(decl_type).
Proof using Type. intros hΓ hnth. now eapply type_Rel. Qed.

(* ------------------------------------------------------------------------- *)
(** *** The three reductions whose reduct is a substitution                   *)
(*                                                                           *)
(*  Beta, zeta and a let-bound variable are the computation rules whose       *)
(*  reduct needs nothing beyond the block this file sits on: substitution for *)
(*  typing gives the first two, and weakening the third, in each case at the  *)
(*  very type the rule concludes at.  The remaining reductions (iota, fix,    *)
(*  the cofix rules, delta and projection) substitute along a DECLARED        *)
(*  telescope instead, and those are the obligations named in                 *)
(*  [PCUICOpenStatementsCore.v].                                             *)
(* ------------------------------------------------------------------------- *)

Lemma ept_beta {Γ na A t a B sA sB} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ;;; Γ ,, vass na sA A |- B : tSort sB ->
  Σ ;;; Γ ,, vass na sA A |- t : B ->
  Σ ;;; Γ |- a : A ->
  ept Γ (tApp na sA sB A B (tLambda na sA sB A B t) a) (t {0 := a}) (B {0 := a}).
Proof using wfΣ.
  intros hj hB ht ha.
  split; [now eapply typing_beta_redex|].
  exact (substitution0 (wfΣ := wfΣ) ht ha).
Qed.

Lemma ept_zeta {Γ na A t a B sA sB} :
  lift_typing typing Σ Γ (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  Σ ;;; Γ ,, vdef na sA a A |- t : B ->
  Σ ;;; Γ ,, vdef na sA a A |- B : tSort sB ->
  ept Γ (tLetIn na sA a A t B) (t {0 := a}) (B {0 := a}).
Proof using wfΣ.
  intros hj ht hB.
  split; [now eapply typing_zeta_redex|].
  (* the let's own body, substituted for the variable it binds *)
  exact (substitution_let (wfΣ := wfΣ) ht).
Qed.

(** The reduct is the declaration's body, lifted past the declaration itself
    and everything in front of it.  [wf_local] types a declaration at the sort
    it records, and weakening keeps that sort, so the lifted body is typed at
    the lifted type with no inversion. *)
Lemma ept_rel {Γ i body decl} :
  wf_local Σ Γ ->
  nth_error Γ i = Some decl ->
  decl.(decl_body) = Some body ->
  ept Γ (tRel i) (lift0 (S i) body) (lift0 (S i) decl.(decl_type)).
Proof using wfΣ.
  intros hΓ hnth hbody.
  split; [now eapply typing_rel_redex|].
  pose proof (hj := All_local_env_nth_error_weaken wfΣ hΓ hnth).
  destruct decl as [dna dbody dty ds]; cbn in hbody |- *.
  subst dbody. cbn in hj. exact (unlift_TermTyp hj).
Qed.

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
(** ** What a binder congruence needs, and where each piece comes from        *)
(*                                                                           *)
(*  Each congruence types its LEFT endpoint by the corresponding [type_*]     *)
(*  rule, out of the premises the rule carries, and that half needs nothing   *)
(*  at all.  The RIGHT endpoint needs three facts, and all three are now      *)
(*  theorems of the block this file sits on top of:                           *)
(*                                                                           *)
(*    [ept_dom_conv]   context conversion for typing, which moves the         *)
(*                     codomain from the left domain to the right one         *)
(*                     (Typing/PCUICContextConversionTyp.v)                   *)
(*    [substitution0]  substitution for typing, which sorts the conclusion's  *)
(*                     type (PCUICSubstitution.v)                            *)
(*    [ept_subst0_cong] substitution congruence for [cumulSpec0], which       *)
(*                     converts the right endpoint's own type to the          *)
(*                     conclusion's (Typing/PCUICSubstCongr.v)                *)
(* ========================================================================= *)

(** The binder's judgement at a CONVERTED domain, and under a name whose
    relevance agrees: [wf_local] now types a declaration at the sort it records,
    so the relevance travels with the judgement and [eq_binder_annot] is exactly
    what lets it move to the other name. *)
Lemma ept_vass_conv {Γ} {na na' : aname} {s A A'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na A s) ->
  Σ ;;; Γ |- A' : tSort s ->
  lift_typing typing Σ Γ (j_vass_s na' A' s).
Proof using Type.
  intros eqna [_ (s0 & _ & e & hrel)] hA'. cbn in e. subst s0.
  rw /eq_binder_annot in eqna. rw -eqna.
  exact (tt, (s; (hA', (conj eq_refl hrel)))).
Qed.

(** The domain's own typing, read off the binder's judgement. *)
Lemma ept_vass_typ {Γ} {na : aname} {s A} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> Σ ;;; Γ |- A : tSort s.
Proof using Type.
  intros [_ (s0 & hA & e & _)]. cbn in e. subst s0. exact hA.
Qed.

(** The two contexts a binder congruence compares, related and well formed.
    [cumul_ctx] relates the SMALLER context to the larger one, so the domain's
    conversion is read right to left. *)
Lemma ept_dom_cc {Γ} {na na' : aname} {s A A'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na A s) ->
  Σ ;;; Γ |- A' : tSort s ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  (cumul_ctx Σ (Γ ,, vass na' s A') (Γ ,, vass na s A)
   × wf_local Σ (Γ ,, vass na' s A'))%type.
Proof using wfΣ.
  intros eqna hj hA' cA.
  pose proof (hA := ept_vass_typ hj).
  pose proof (wfΓ := typing_wf_local hA).
  split.
  - constructor; [exact (cumul_ctx_pb_refl wfΓ)|].
    eapply all_decls_alpha_vass; [now symmetry|].
    split; [|exact hA].
    eapply cumul_Sym. exact cA.
  - apply (All_local_env_snoc wfΓ). exact (ept_vass_conv eqna hj hA').
Qed.

Lemma ept_dom_conv {Γ} {na na' : aname} {s A A' t T} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na A s) ->
  Σ ;;; Γ |- A' : tSort s ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  Σ ;;; Γ ,, vass na s A |- t : T ->
  Σ ;;; Γ ,, vass na' s A' |- t : T.
Proof using wfΣ.
  intros eqna hj hA' cA ht.
  destruct (ept_dom_cc eqna hj hA' cA) as [hcc wf'].
  exact (context_cumulativity_typing hcc wf' ht).
Qed.

(** The same, on a conversion rather than a typing. *)
Lemma ept_dom_conv_cumul {Γ} {na na' : aname} {s A A' pb t u T} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na A s) ->
  Σ ;;; Γ |- A' : tSort s ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  cumulSpec0 typing Σ (Γ ,, vass na s A) pb t u T ->
  cumulSpec0 typing Σ (Γ ,, vass na' s A') pb t u T.
Proof using wfΣ.
  intros eqna hj hA' cA ht.
  destruct (ept_dom_cc eqna hj hA' cA) as [hcc wf'].
  exact (context_cumulativity_cumulSpec0 hcc wf' ht).
Qed.

(** Substitution congruence at ONE hole, on both the term and its type: this is
    [conv_subst0] followed by substituting the codomain's own conversion along
    the right-hand argument. *)
Lemma ept_subst0_cong {Γ} {na : aname} {s A B B' sB a a'} :
  Σ ;;; Γ ,, vass na s A |- B : tSort sB ->
  cumulSpec0 typing Σ (Γ ,, vass na s A) Conv B B' (tSort sB) ->
  Σ ;;; Γ |- a : A -> Σ ;;; Γ |- a' : A ->
  cumulSpec0 typing Σ Γ Conv a a' A ->
  cumulSpec0 typing Σ Γ Conv (B {0 := a}) (B' {0 := a'}) (tSort sB).
Proof using wfΣ.
  intros hB cB ha ha' ca.
  pose proof (wfext := typing_wf_local hB).
  pose proof (wfΓ := fst (All_local_env_tip wfext)).
  assert (hcl : is_closed_context Γ) by exact (wf_local_closed_context wfΓ).
  eapply cumul_Trans; [exact hcl| |].
  - exact (conv_subst0 (wfΣ := wfΣ) hB ha ha' ca).
  - (* the codomain's own conversion, substituted along [a'] *)
    exact (conv_subslet_subst_conv (Ξ := [vass na s A]) (s := [a']) wfΓ wfext
             (subslet_ass_tip ha') cB).
Qed.

(* ========================================================================= *)
(** ** The congruences                                                       *)
(* ========================================================================= *)

  (** [hj] is the binder's judgement, which [cumul_App] carries as its two
      sibling congruences [cumul_Prod] and [cumul_Lambda] do, and which
      [type_App] carries for the same reason: sorting the RIGHT node's product
      by [type_Prod] needs the binder's relevance, and [wf_local] stores a
      declaration's sort existentially, so it cannot be read back off the
      context.  The alternative would have been to sort the left product by
      validity and invert it. *)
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
  Proof using wfΣ.
    intros hj cA [hA hA'] cB [hB hB'] [ht ht'] cu [hu hu'].
    (* The left endpoint is [type_App] on the left halves, and nothing else. *)
    split; [now eapply type_App|].
    (* The binder's judgement at the RIGHT domain, which is [hj] with its type
       replaced and its relevance kept. *)
    pose proof (hj' := ept_vass_conv (na' := na) eq_refl hj hA').
    (* The right node carries [A'] and [B'], so [type_App] on it asks for the
       codomain in the RIGHT domain's context.  That is the one place a
       congruence needs context conversion. *)
    assert (hB'' : Σ ;;; Γ ,, vass na sA A' |- B' : tSort sB)
      by exact (ept_dom_conv (na' := na) eq_refl hj hA' cA hB').
    assert (hu'' : Σ ;;; Γ |- u' : A')
      by (eapply type_Cumul; [exact hu'|exact hA'|exact cA]).
    assert (ht'' : Σ ;;; Γ |- t' : tProd na sA sB A' B').
    { eapply type_Cumul; [exact ht'| |].
      - eapply type_Prod; [exact hj'|exact hB''].
      - eapply cumul_Prod; [reflexivity|exact hj|exact cA|exact cB]. }
    eapply type_Cumul.
    - eapply type_App; [exact hj'|exact hB''|exact ht''|exact hu''].
    - exact (substitution0 (wfΣ := wfΣ) hB hu).
    - eapply cumul_Sym. exact (ept_subst0_cong hB cB hu hu' cu).
  Qed.

(** [cumul_Prod]'s two nodes share their sorts, so the conclusion's type is the
    same on both sides and nothing has to be moved afterwards. *)
Lemma ept_Prod {Γ} {na na' : aname} {A A' B B' sA sB} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
  ept Γ A A' (tSort sA) ->
  ept (Γ ,, vass na sA A) B B' (tSort sB) ->
  ept Γ (tProd na sA sB A B) (tProd na' sA sB A' B')
      (tSort (Sort.sort_of_product sA sB)).
Proof using wfΣ.
  intros eqna hj cA [_ hA'] [hB hB'].
  split; eapply type_Prod.
  - exact hj.
  - exact hB.
  - exact (ept_vass_conv eqna hj hA').
  - exact (ept_dom_conv eqna hj hA' cA hB').
Qed.

(** [cumul_Lambda] concludes at the LEFT node's product, so the right endpoint
    is typed at its own and moved by [cumul_Prod] on the same premises. *)
Lemma ept_Lambda {Γ} {na na' : aname} {A A' B B' t t' sA sB} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
  ept Γ A A' (tSort sA) ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
  ept (Γ ,, vass na sA A) B B' (tSort sB) ->
  ept (Γ ,, vass na sA A) t t' B ->
  ept Γ (tLambda na sA sB A B t) (tLambda na' sA sB A' B' t')
      (tProd na sA sB A B).
Proof using wfΣ.
  intros eqna hj cA [_ hA'] cB [hB hB'] [ht ht'].
  pose proof (hj' := ept_vass_conv eqna hj hA').
  split; [now eapply type_Lambda|].
  eapply type_Cumul with (A := tProd na' sA sB A' B')
                         (s := Sort.sort_of_product sA sB).
  - eapply type_Lambda.
    + exact hj'.
    + exact (ept_dom_conv eqna hj hA' cA hB').
    + (* the right node's body is typed at ITS codomain annotation *)
      refine (ept_dom_conv eqna hj hA' cA _).
      eapply type_Cumul; [exact ht'|exact hB'|exact cB].
  - eapply type_Prod; [exact hj|exact hB].
  - eapply cumul_Sym. eapply cumul_Prod; [exact eqna|exact hj|exact cA|exact cB].
Qed.

(* ------------------------------------------------------------------------- *)
(** *** The let congruence                                                    *)
(*                                                                           *)
(*  A let cannot follow the [vass] pattern.  Its body is SUBSTITUTED into the *)
(*  conclusion's type, and a [subslet] entry for a [vdef] IS the             *)
(*  declaration's body, so no [well_subst] sends the left context to the      *)
(*  right one's body.  The gap between [codom {0 := t}] and                   *)
(*  [codom' {0 := t'}] is therefore closed in two steps: the codomain's own   *)
(*  conversion substituted along [t], and then the SAME term substituted      *)
(*  along two related substitutions into two DIFFERENT contexts, which is     *)
(*  what [conv_subslet2] and [typing_subst_congr_list2] relate.               *)
(* ------------------------------------------------------------------------- *)

(** The two [vdef] contexts a let congruence compares.  As at [ept_dom_cc] the
    conversions are read right to left, and the body's is carried to the LEFT
    declaration's type, which is the converted one. *)
Lemma ept_vdef_cc {Γ} {na na' : aname} {s t t' A A'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (Judge (Some t) A (Some s) (Some na.(binder_relevance))) ->
  Σ ;;; Γ |- A' : tSort s -> Σ ;;; Γ |- t' : A ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  cumulSpec0 typing Σ Γ Conv t t' A ->
  (cumul_ctx Σ (Γ ,, vdef na' s t' A') (Γ ,, vdef na s t A)
   × wf_local Σ (Γ ,, vdef na' s t' A'))%type.
Proof using wfΣ.
  intros eqna hj hA' ht' cA ct.
  destruct hj as [ht (s0 & hA & e & hrel)]. cbn in ht, hA, e. subst s0.
  pose proof (wfΓ := typing_wf_local hA).
  assert (ht'' : Σ ;;; Γ |- t' : A')
    by (eapply type_Cumul; [exact ht'|exact hA'|exact cA]).
  assert (ct' : cumulSpec0 typing Σ Γ Conv t' t A').
  { eapply cumul_Cumul; [|exact hA'|exact cA].
    eapply cumul_Sym. exact ct. }
  split.
  - constructor; [exact (cumul_ctx_pb_refl wfΓ)|].
    eapply all_decls_alpha_vdef.
    + now symmetry.
    + (* the body's conversion, at the LEFT declaration's type *)
      split; [exact ct'|]. eapply type_Cumul; [exact ht|exact hA'|exact cA].
    + split; [|exact hA]. eapply cumul_Sym. exact cA.
  - apply (All_local_env_snoc wfΓ). cbn.
    rw /eq_binder_annot in eqna. rw -eqna.
    exact (ht'', (s; (hA', (conj eq_refl hrel)))).
Qed.

Lemma ept_LetIn {Γ} {na na' : aname} {s s2 t t' A A' u u' B B'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (Judge (Some t) A (Some s) (Some na.(binder_relevance))) ->
  cumulSpec0 typing Σ Γ Conv t t' A ->
  ept Γ t t' A ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  ept Γ A A' (tSort s) ->
  cumulSpec0 typing Σ (Γ ,, vdef na s t A) Conv B B' (tSort s2) ->
  ept (Γ ,, vdef na s t A) B B' (tSort s2) ->
  ept (Γ ,, vdef na s t A) u u' B ->
  ept Γ (tLetIn na s t A u B) (tLetIn na' s t' A' u' B') (B {0 := t}).
Proof using wfΣ.
  intros eqna hj ct [ht ht'] cA [hA hA'] cB [hB hB'] [hu hu'].
  destruct (ept_vdef_cc eqna hj hA' ht' cA ct) as [hcc wf'].
  pose proof (wfΓ := typing_wf_local hA).
  pose proof (wfext := typing_wf_local hB).
  (* the subslet that instantiates the let on the LEFT *)
  pose proof (hsl := subslet_def_tip (na := na) (sT := s) ht).
  split; [now eapply type_LetIn|].
  eapply type_Cumul with (A := B' {0 := t'}) (s := s2).
  - eapply type_LetIn.
    + destruct hj as [_ (s0 & _ & e & hrel)]. cbn in e. subst s0.
      rw /eq_binder_annot in eqna. rw -eqna.
      refine (_, (s; (hA', (conj eq_refl hrel)))).
      eapply type_Cumul; [exact ht'|exact hA'|exact cA].
    + exact (context_cumulativity_typing hcc wf' hB').
    + refine (context_cumulativity_typing hcc wf' _).
      eapply type_Cumul; [exact hu'|exact hB'|exact cB].
  - exact (substitution (Δ := []) hsl hB).
  - eapply cumul_Sym.
    eapply cumul_Trans; [exact (wf_local_closed_context wfΓ)| |].
    + (* the codomain's own conversion, instantiated at [t] *)
      exact (conv_subslet_subst_conv (Ξ := [vdef na s t A]) (s := [t])
               wfΓ wfext hsl cB).
    + (* the SAME codomain, at two related substitutions into two contexts.
         The constructor's entries are the declaration's bodies substituted, so
         the relation is built at that shape and normalised afterwards. *)
      assert (hsl2 : conv_subslet2 (Σ := Σ) Γ [subst0 [] t] [subst0 [] t']
                       [vdef na s t A] [vdef na' s t' A']).
      { refine (conv_subslet2_def Γ [] [] [] [] na na' s s A A' t t'
                  (conv_subslet2_nil Γ) _ _ _); rw !subst_empty.
        - exact ht.
        - eapply type_Cumul; [exact ht'|exact hA'|exact cA].
        - exact ct. }
      rw !subst_empty in hsl2.
      exact (typing_subst_congr_list2 (Δ := [vdef na s t A])
               (Δ' := [vdef na' s t' A']) wfΓ wf' hcc hsl2 hB').
Qed.

(* ------------------------------------------------------------------------- *)
(** *** The two fixpoint congruences                                         *)
(*                                                                           *)
(*  [cumul_Fix] and [cumul_CoFix] mirror their typing rules on BOTH           *)
(*  mfixpoints, so each endpoint is its own [type_Fix].  The two conclusion   *)
(*  types differ, being the two definitions' declared types, and              *)
(*  [cumul_mfixpoint] compares exactly those, at the sort the definition      *)
(*  records; [on_def_type] now sorts a definition's type AT that sort, so the *)
(*  [type_Cumul] that brings the right endpoint over has its sort to hand.    *)
(* ------------------------------------------------------------------------- *)

(** The declared type of one definition of a well formed mfixpoint, at the sort
    the definition records. *)
Lemma ept_dtype_sorting {Γ mfix idx decl} :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  nth_error mfix idx = Some decl ->
  Σ ;;; Γ |- decl.(dtype) : tSort decl.(dsort).
Proof using Type.
  intros hty hnth.
  eapply nth_error_all in hnth; [|exact hty].
  destruct hnth as [_ (s0 & hdty & e & _)]. cbn in hdty, e. subst s0. exact hdty.
Qed.

Lemma ept_Fix {Γ mfix mfix' idx decl} :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
  cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A) Γ mfix mfix' ->
  ept Γ (tFix mfix idx) (tFix mfix' idx) decl.(dtype).
Proof using wfΣ.
  intros hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 hwf1 hwf2 hmf.
  split; [now eapply type_Fix|].
  destruct (All2_nth_error_Some _ _ hmf hnth) as [decl' [hnth' hd]].
  eapply type_Cumul with (A := decl'.(dtype)) (s := decl.(dsort)).
  - now eapply type_Fix.
  - exact (ept_dtype_sorting hty1 hnth).
  - eapply cumul_Sym. exact hd.1.
Qed.

Lemma ept_CoFix {Γ mfix mfix' idx decl} :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
  cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A) Γ mfix mfix' ->
  ept Γ (tCoFix mfix idx) (tCoFix mfix' idx) decl.(dtype).
Proof using wfΣ.
  intros hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 hwf1 hwf2 hmf.
  split; [now eapply type_CoFix|].
  destruct (All2_nth_error_Some _ _ hmf hnth) as [decl' [hnth' hd]].
  eapply type_Cumul with (A := decl'.(dtype)) (s := decl.(dsort)).
  - now eapply type_CoFix.
  - exact (ept_dtype_sorting hty1 hnth).
  - eapply cumul_Sym. exact hd.1.
Qed.

End EndpointTyping.
