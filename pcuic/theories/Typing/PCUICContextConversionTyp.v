(* Distributed under the terms of the MIT license. *)
(** * Context conversion for typing and for typed conversion, simultaneously.

    Port of upstream [Typing/PCUICContextConversionTyp.v] to the fully typed
    conversion fork.  It is deliberately written in the shape of
    [Typing/PCUICRenameTyp.v] and [Typing/PCUICInstTyp.v]: same two motives,
    same per-extension transport lemmas, same single pass through
    [PCUICCumulSize.typing_cumulSpec0_ind].  The duplication between the three
    is a decision, not an oversight; removing it would mean an abstract
    framework over renaming, instantiation and context conversion, which has
    been declined on the grounds that the sigma calculus already serves that
    purpose.

    ** What is taken on trust

    Nothing.  Unlike its two predecessors this file has no parked rule:
    [cumul_iota_irrel] is proved here like every other rule.  The reason is
    that this client keeps the terms fixed and moves only the context, so the
    [make_projections] encoding in that rule's conclusion is literally the same
    term on both sides and needs no commutation lemma.  What blocked renaming
    and instantiation there was [rename_make_projections] / its [inst]
    counterpart; there is no context-conversion analogue to prove.

    ** One change to the statement: the context relation carries typing

    The hypothesis is not [cumul_pb_context (cumulSpec0 typing) Cumul Σ Γ' Γ]
    but [cumul_pb_context cumul_typed Cumul Σ Γ' Γ], where

      [cumul_typed Σ Γ pb t u A := (Σ ;;; Γ ⊢ t ≤s[pb] u : A) × (Σ ;;; Γ |- u : A)].

    That is, each declaration of the relation carries, besides the conversion
    of the two declared types, the typing of the RIGHT-HAND one at the very
    sort the conversion is indexed by.  The [type_Rel] case forces it and
    nothing weaker will do.  Spelled out: [type_Rel] at [Γ'] types [tRel n] at
    [lift0 (S n) decl'.(decl_type)], the goal is at [lift0 (S n)
    decl.(decl_type)], and the step between them is [type_Cumul], whose second
    premise is [Σ ;;; Γ' |- lift0 (S n) decl.(decl_type) : tSort s] with [s]
    the sort of the conversion stored in the context relation.  The well
    formedness of [Γ] does supply a typing of [decl.(decl_type)], but at the
    sort [wf_local] happens to record, and re-indexing a typing from one sort
    to another is uniqueness of sorts, which this branch does not have.
    Getting that premise out of the conversion alone is exactly
    [PCUICCumulTyping.Cumulativity_implies_typing], which is what this file
    exists to help prove; assuming it here would be circular.  The same
    obstruction reappears in [cumul_rel], and the same decoration answers it.

    The decoration costs the clients nothing.  Every context relation built in
    this development is built either from a well-formed context, where
    [wf_local] supplies both components ([cumul_ctx_pb_refl] below), or from a
    conversion whose typing side is already in hand, which is the situation of
    all four right halves of [PCUICCumulTyping.v] that name context
    conversion: their induction hypothesis types both sides of every premise.

    ** One hypothesis dropped: [is_closed_context Γ]

    [PCUICRenameTyp.v] and [PCUICInstTyp.v] carry [is_closed_context Γ] on the
    conversion motive because several of their rules invoke
    [PCUICOnFreeVarsSpec.cumulSpec0_is_open] to see that a binder type is open
    before pushing it onto the context.  Here the target context is given
    well formed and every extension of it is built from a [typing] derivation,
    so openness is never needed: [is_closed_context Γ'], where a rule wants it
    ([cumul_Trans]), comes from [wf_local Σ Γ'] through
    [wf_local_closed_context].  The hypothesis is therefore not part of the
    statement.

    ** Which family of [PCUICCumulSize] helpers fits

    [ConjMapHelpers], not [ConjImplHelpers].  [ConjImplHelpers] takes its
    implication at an ARBITRARY context, [forall Delta t T, ... -> Q Delta t T],
    and the motive here can only be discharged at the ONE [Gamma] the caller
    holds a context relation out of, exactly as for renaming.  So the
    [*_conj_impl] family is unusable, and the [*_conj_map] family, whose
    implication fixes [Gamma] and lands in a separate target context [Delta],
    is the one that fits, with the term map [h] taken to be the identity.
    The two families split on whether the TARGET RELATION is uniform in the
    context: [ConjImplHelpers] fits a client whose conclusion holds at every
    context at once (environment weakening), while a client that keeps the
    terms fixed but moves the context is on the [ConjMapHelpers] side.

    Neither family is used in the end.  At the identity map the
    [*_conj_map] statements return [map h l], [judgment_map h j],
    [map_decl h d], none of which is convertible to its argument, so every
    call site would have to undo the identity map by rewriting first.  Each
    transport below is therefore written out, which costs two to five lines
    apiece and reads better.  That is a fact about identity instances of the
    combinators, not about which family fits: a client that moved the terms
    as well as the context would want [ConjMapHelpers] here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases
  PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv
  PCUICClosed PCUICEquality PCUICOnFreeVars PCUICGuardCondition
  PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnvConv PCUICWeakeningEnvTyp PCUICClosedConv PCUICClosedTyp
  PCUICRenameConv PCUICRenameTyp PCUICWeakeningConv PCUICWeakeningTyp.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
Set Equations With UIP.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(* ========================================================================= *)
(** * The context relation                                                   *)
(* ========================================================================= *)

(** The four-place conversion the context relation is instantiated at: a typed
    conversion together with the typing of its right-hand side.  See the
    header for why the typing is there. *)
Definition cumul_typed `{cf : checker_flags}
  (Σ : global_env_ext) (Γ : context) pb (t u A : term) : Type :=
  ((@cumulSpec0 cf typing Σ Γ pb t u A) × (Σ ;;; Γ |- u : A))%type.

Definition cumul_ctx_pb `{cf : checker_flags} pb (Σ : global_env_ext) (Γ' Γ : context) : Type :=
  cumul_pb_context (@cumul_typed cf) pb Σ Γ' Γ.

Abbreviation cumul_ctx Σ Γ' Γ := (cumul_ctx_pb Cumul Σ Γ' Γ).
Abbreviation conv_ctx Σ Γ' Γ := (cumul_ctx_pb Conv Σ Γ' Γ).

Section ContextRelation.
Context {cf : checker_flags}.
Context {Σ : global_env_ext}.

(** Forgetting the typing decoration; this is the relation
    [PCUICGuardCondition.guard_context_cumulativity] asks for. *)
Lemma cumul_ctx_pb_undec {pb Γ' Γ} :
  cumul_ctx_pb pb Σ Γ' Γ -> cumul_pb_context (@cumulSpec0 cf typing) pb Σ Γ' Γ.
Proof using Type.
  intro h. eapply All2_fold_impl; [exact h|].
  intros Δ Δ' d d' hd.
  eapply All_decls_alpha_pb_impl; [|exact hd].
  now intros ? ? ? ? [].
Qed.

(** The two projections out of one related declaration pair. *)
Lemma cumul_decls_type {pb Δ d d'} :
  All_decls_alpha_pb pb (cumul_typed Σ Δ) d d' ->
  ∑ s, ((@cumulSpec0 cf typing Σ Δ pb d.(decl_type) d'.(decl_type) (tSort s))
        × (Σ ;;; Δ |- d'.(decl_type) : tSort s))%type.
Proof using Type.
  destruct 1; cbn; exists s; exact eqt.
Qed.

Lemma cumul_decls_body {pb Δ d d' body} :
  All_decls_alpha_pb pb (cumul_typed Σ Δ) d d' ->
  d'.(decl_body) = Some body ->
  ∑ body', ((d.(decl_body) = Some body')
            × (@cumulSpec0 cf typing Σ Δ Conv body' body d.(decl_type)))%type.
Proof using Type.
  destruct 1; cbn; intro e; [discriminate e|].
  noconf e. exists b. split; [reflexivity|exact eqb.1].
Qed.

(** Reflexivity on a well-formed context, and the one-declaration extension it
    is built from. *)
Lemma cumul_pb_decls_refl {pb Δ decl} :
  lift_typing0 (typing Σ Δ) (j_decl decl) ->
  All_decls_alpha_pb pb (cumul_typed Σ Δ) decl decl.
Proof using Type.
  destruct decl as [na [b|] ty]; intros (Htm & s & Hty & _); cbn in *.
  - eapply all_decls_alpha_vdef.
    + reflexivity.
    + split; [now apply cumul_spec_refl|exact Htm].
    + split; [now apply cumul_spec_refl|exact Hty].
  - eapply all_decls_alpha_vass.
    + reflexivity.
    + split; [now apply cumul_spec_refl|exact Hty].
Qed.

Lemma cumul_ctx_pb_refl {pb Γ} : wf_local Σ Γ -> cumul_ctx_pb pb Σ Γ Γ.
Proof using Type.
  induction 1 as [|Γ0 na ty wfΓ0 ih hj|Γ0 na b ty wfΓ0 ih hj];
    constructor; try assumption.
  - exact (cumul_pb_decls_refl (decl := vass na ty) hj).
  - exact (cumul_pb_decls_refl (decl := vdef na b ty) hj).
Qed.

(** The [Conv] specialisation: a converted context is in particular a
    cumulative one. *)
Lemma conv_ctx_cumul_ctx {Γ' Γ} : conv_ctx Σ Γ' Γ -> cumul_ctx Σ Γ' Γ.
Proof using Type.
  intro h. eapply All2_fold_impl; [exact h|].
  intros Δ Δ' d d' hd. destruct hd as [na na' t t' s eqna eqt
                                      |na na' b t b' t' s eqna eqb eqt].
  - eapply all_decls_alpha_vass; [exact eqna|].
    split; [|exact eqt.2].
    eapply cumul_Sym, cumul_Sym; exact eqt.1.
  - eapply all_decls_alpha_vdef; [exact eqna|exact eqb|].
    split; [|exact eqt.2].
    eapply cumul_Sym, cumul_Sym; exact eqt.1.
Qed.

End ContextRelation.

(* ========================================================================= *)
(** * Context conversion for typing and for typed conversion                 *)
(* ========================================================================= *)

Section ContextConversion.

Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The two motives.  Neither carries [is_closed_context]; see the header. *)

Definition cc_typing_pred (Γ : context) (t A : term) : Type :=
  forall Γ', cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' -> Σ ;;; Γ' |- t : A.

Definition cc_cumul_pred (Γ : context) pb (t u A : term) : Type :=
  forall Γ', cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
    @cumulSpec0 cf typing Σ Γ' pb t u A.

Abbreviation cc_conj :=
  (fun Γ t T => ((Σ ;;; Γ |- t : T) × cc_typing_pred Γ t T)%type).

Abbreviation cc_cconj :=
  (fun Γ pb t u A =>
     ((@cumulSpec0 cf typing Σ Γ pb t u A) × cc_cumul_pred Γ pb t u A)%type).

(** ** The per-premise transport lemmas *)

Lemma lt_cc {Γ Γ' j} :
  lift_typing1 cc_conj Γ j ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  lift_typing0 (typing Σ Γ') j.
Proof using Type.
  intros X h w. eapply lift_typing_impl; [exact X|].
  intros t T [_ ih]. exact (ih _ h w).
Qed.

Lemma cc_snoc_all {Γ Γ' decl} :
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  lift_typing0 (typing Σ Γ') (j_decl decl) ->
  (wf_local Σ (Γ' ,, decl) × cumul_ctx Σ (Γ' ,, decl) (Γ ,, decl))%type.
Proof using Type.
  intros h w hj. split.
  - exact (All_local_env_snoc w hj).
  - constructor; [exact h|exact (cumul_pb_decls_refl hj)].
Qed.

(** [wf_local] of an extended target context, and the extended relation,
    straight from the premise the induction principle hands over. *)
Lemma wfl_cc {Γ Ξ Γ'} :
  All_local_env (lift_typing1 cc_conj) (Γ ,,, Ξ) ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  (wf_local Σ (Γ' ,,, Ξ) × cumul_ctx Σ (Γ' ,,, Ξ) (Γ ,,, Ξ))%type.
Proof using Type.
  intros X h w.
  eapply All_local_env_app_inv in X as [_ X].
  induction Ξ as [|d Ξ ih] in X |- *.
  - split; [exact w|exact h].
  - apply All_local_rel_tip in X as [X hj].
    destruct (ih X) as [w' h'].
    exact (cc_snoc_all h' w' (lt_cc hj h' w')).
Qed.

Lemma all_on_def_type_cc {Γ Γ' mfix} :
  All (on_def_type (lift_typing1 cc_conj) Γ) mfix ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ') mfix.
Proof using Type.
  intros X h w. eapply All_impl; [exact X|].
  intros d hd. exact (lt_cc hd h w).
Qed.

Lemma all_on_def_body_cc {Γ Γ' types mfix} :
  All (on_def_body (lift_typing1 cc_conj) types Γ) mfix ->
  cumul_ctx Σ (Γ' ,,, types) (Γ ,,, types) -> wf_local Σ (Γ' ,,, types) ->
  All (on_def_body (lift_typing1 (typing Σ)) types Γ') mfix.
Proof using Type.
  intros X h w. eapply All_impl; [exact X|].
  intros d hd. exact (lt_cc hd h w).
Qed.

Lemma ctx_inst_cc {Γ Γ' args Ξ} :
  ctx_inst cc_conj Γ args Ξ ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  ctx_inst (typing Σ) Γ' args Ξ.
Proof using Type.
  intros X h w.
  induction X as [|na t i inst Ξ' Hty X ih|na b t inst Ξ' X ih]; constructor.
  - exact (Hty.2 _ h w).
  - exact ih.
  - exact ih.
Qed.

Lemma is_relevant_cc {Γ Γ' A} :
  is_relevant (fun (_ : global_env_ext) Δ t T => cc_conj Δ t T) Σ Γ A ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  is_relevant typing Σ Γ' A.
Proof using Type.
  intros [s [[_ ih] hr]] h w. exists s. exact (ih _ h w, hr).
Qed.

Lemma is_irrelevant_cc {Γ Γ' A} :
  is_irrelevant (fun (_ : global_env_ext) Δ t T => cc_conj Δ t T) Σ Γ A ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  is_irrelevant typing Σ Γ' A.
Proof using Type.
  intros [s [[_ ih] hr]] h w. exists s. exact (ih _ h w, hr).
Qed.

Lemma prim_hyps_cc {Γ Γ' p} :
  primitive_typing_hyps (fun (_ : global_env_ext) Δ t T => cc_conj Δ t T) Σ Γ p ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  primitive_typing_hyps typing Σ Γ' p.
Proof using Type.
  intros [i|fl|st|a wfu [hty ihty] [hdef ihdef] hvalue] h w.
  1-3: constructor.
  constructor.
  - exact wfu.
  - exact (ihty _ h w).
  - exact (ihdef _ h w).
  - eapply All_impl; [exact hvalue|]. intros x [_ ih]. exact (ih _ h w).
Qed.

Lemma all3_cc {Γ Γ' pb l1 l2 l3} :
  All3 (cc_cconj Γ pb) l1 l2 l3 ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  All3 (fun t u A => @cumulSpec0 cf typing Σ Γ' pb t u A) l1 l2 l3.
Proof using Type.
  intros X h w. induction X as [|x y z l l' l'' r rs ih]; constructor; [|exact ih].
  exact (r.2 _ h w).
Qed.

(** ** The two [tCase] side-condition records *)

Lemma csc_cc {Γ Γ' ci p ps mdecl idecl indices predctx} :
  case_side_conditions
    (fun _ Δ => All_local_env (lift_typing1 cc_conj) Δ)
    (fun (_ : global_env_ext) Δ t T => cc_conj Δ t T)
    Σ Γ ci p ps mdecl idecl indices predctx ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ' ci p ps mdecl idecl
    indices predctx.
Proof using Type.
  intros [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof] h w.
  econstructor; tea.
  - exact (fst (wfl_cc wfpctx h w)).
  - exact (ctx_inst_cc ind_inst h w).
Qed.

Lemma cbt_cc {Γ Γ' ci p ps mdecl idecl ptm brs} :
  case_branch_typing
    (fun _ Δ => All_local_env (lift_typing1 cc_conj) Δ)
    (fun (_ : global_env_ext) Δ t T => cc_conj Δ t T)
    Σ Γ ci p ps mdecl idecl ptm brs ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ' ci p ps mdecl idecl
    ptm brs.
Proof using Type.
  intros [wfbrs Hbrs] h w.
  econstructor; [exact wfbrs|].
  eapply All2i_impl; [exact Hbrs|].
  intros i cdecl br (eqbctx & wfbrctx & (hbod & ihbod) & (hbty & ihbty)).
  destruct (wfl_cc wfbrctx h w) as [w' h'].
  split; [exact eqbctx|].
  split; [exact w'|].
  split; [exact (ihbod _ h' w')|exact (ihbty _ h' w')].
Qed.

(** ** The [cumul_predicate], [cumul_branches] and [cumul_mfixpoint] premises *)

Lemma cumul_predicate_cc {Γ Γ' p p' pty ps} :
  cumul_predicate (fun Δ => cc_cconj Δ Conv) (compare_universe Σ Conv) Γ p p' pty ps ->
  All_local_env (lift_typing1 cc_conj) (Γ ,,, PCUICCases.inst_case_predicate_context p) ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  cumul_predicate (fun Δ t u A => @cumulSpec0 cf typing Σ Δ Conv t u A)
    (compare_universe Σ Conv) Γ' p p' pty ps.
Proof using Type.
  intros [hpars [huniv [hctx [hret ihret]]]] wfp h w.
  destruct (wfl_cc wfp h w) as [w' h'].
  exact (all3_cc hpars h w, (huniv, (hctx, ihret _ h' w'))).
Qed.

Lemma cumul_branches_cc {Γ Γ' p brs brs' typs} :
  All (fun br =>
        All_local_env (lift_typing1 cc_conj) (Γ ,,, inst_case_branch_context p br)) brs ->
  cumul_branches (fun Δ => cc_cconj Δ Conv) Γ p brs brs' typs ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  cumul_branches (fun Δ t u A => @cumulSpec0 cf typing Σ Δ Conv t u A) Γ' p brs brs' typs.
Proof using Type.
  intros hall X h w.
  unfold cumul_branches, cumul_branch in *.
  eapply All3_All_mix_left in X; [|exact hall]. clear hall.
  induction X as [|br br' ty l l' l'' r rs ih]; [constructor|].
  destruct r as [wfbr [eqb [hbod ihbod]]].
  destruct (wfl_cc wfbr h w) as [w' h'].
  constructor; [|exact ih].
  split; [exact eqb|exact (ihbod _ h' w')].
Qed.

Lemma cumul_mfixpoint_cc {Γ Γ' mfix mfix'} :
  All_local_env (lift_typing1 cc_conj) (Γ ,,, fix_context mfix) ->
  cumul_mfixpoint (fun Δ => cc_cconj Δ Conv) Γ mfix mfix' ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  cumul_mfixpoint (fun Δ t u A => @cumulSpec0 cf typing Σ Δ Conv t u A) Γ' mfix mfix'.
Proof using Type.
  intros wff X h w.
  destruct (wfl_cc wff h w) as [w' h'].
  eapply All2_impl; [exact X|].
  intros d d' [s [[cty icty] [[cbod icbod] [hrarg hname]]]].
  exists s.
  exact (icty _ h w, (icbod _ h' w', (hrarg, hname))).
Qed.

(** ** [type_Rel] and [cumul_rel]: the declaration found at index [n]

    Both rules read a declaration out of the source context, so both have to
    move to the corresponding declaration of the target one and pay for the
    difference with the conversion the context relation stores.  That
    conversion lives in the tail [skipn (S n) Γ'] and has to be weakened back
    into [Γ'], which is why this file is downstream of
    [Typing/PCUICWeakeningTyp.v]. *)

Lemma cc_lift_typing {Γ' n t T} :
  wf_local Σ Γ' -> n <= #|Γ'| ->
  Σ ;;; skipn n Γ' |- t : T ->
  Σ ;;; Γ' |- lift0 n t : lift0 n T.
Proof using wfΣ.
  intros w hn ht.
  rewrite -(firstn_skipn n Γ') in w |- *.
  eapply weakening_length; tea.
  rewrite length_firstn; lia.
Qed.

Lemma cc_lift_cumul {Γ' n pb M N A} :
  wf_local Σ Γ' -> n <= #|Γ'| ->
  @cumulSpec0 cf typing Σ (skipn n Γ') pb M N A ->
  @cumulSpec0 cf typing Σ Γ' pb (lift0 n M) (lift0 n N) (lift0 n A).
Proof using wfΣ.
  intros w hn hc.
  assert (hcl : is_closed_context (skipn n Γ'))
    by exact (wf_local_closed_context (All_local_env_skipn n w)).
  assert (e : n = #|firstn n Γ'|) by (rewrite length_firstn; lia).
  rewrite -(firstn_skipn n Γ') in w |- *.
  rewrite {3 4 5}e.
  exact (weakening_cumulSpec0_0 w hcl hc).
Qed.

Lemma cumul_ctx_nth {Γ Γ' n decl} :
  cumul_ctx Σ Γ' Γ -> nth_error Γ n = Some decl ->
  ∑ decl', ((nth_error Γ' n = Some decl')
            × All_decls_alpha_pb Cumul (cumul_typed Σ (skipn (S n) Γ')) decl' decl)%type.
Proof using Type.
  intros h e.
  destruct (All2_fold_nth_r h e) as [decl' [hnth [_ hd]]].
  exists decl'. split; [exact hnth|exact hd].
Qed.

(** ** The simultaneous induction *)

Lemma typing_cumulSpec0_context_cumulativity :
  (forall Γ t A, Σ ;;; Γ |- t : A -> cc_typing_pred Γ t A)
  × (forall Γ pb t u A, @cumulSpec0 cf typing Σ Γ pb t u A -> cc_cumul_pred Γ pb t u A).
Proof using wfΣ.
  apply (typing_cumulSpec0_ind Σ cc_typing_pred cc_cumul_pred).

  (* ---------------------------------------------------------------- *)
  (* T1. type_Rel *)
  - intros Γ n decl wfΓ hnth Γ' h w.
    destruct (cumul_ctx_nth h hnth) as [decl' [hnth' hd]].
    assert (hlt : S n <= #|Γ'|)
      by (apply nth_error_Some_length in hnth'; lia).
    destruct (cumul_decls_type hd) as [s [hcum hty]].
    eapply type_Cumul.
    + exact (type_Rel Σ Γ' n decl' w hnth').
    + exact (cc_lift_typing w hlt hty).
    + eapply cumulSpec0_change_pb. exact (cc_lift_cumul w hlt hcum).

  (* T2. type_Sort *)
  - intros Γ s wfΓ hs Γ' h w.
    exact (type_Sort Σ Γ' s w hs).

  (* T3. type_Prod *)
  - intros Γ na A B s1 s2 X hB ihB Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na A s1)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na A) h w (lift_sorting_forget_univ HA))
      as [wext hext].
    exact (type_Prod Σ Γ' na A B s1 s2 HA (ihB _ hext wext)).

  (* T4. type_Lambda *)
  - intros Γ na A t B X ht iht Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass na A)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na A) h w HA) as [wext hext].
    exact (type_Lambda Σ Γ' na A t B HA (iht _ hext wext)).

  (* T5. type_LetIn *)
  - intros Γ na b B t A X ht iht Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vdef na b B)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vdef na b B) h w HA) as [wext hext].
    exact (type_LetIn Σ Γ' na b B t A HA (iht _ hext wext)).

  (* T6. type_App *)
  - intros Γ t na A B s u hty ihty ht iht hu ihu Γ' h w.
    exact (type_App Σ Γ' t na A B s u (ihty _ h w) (iht _ h w) (ihu _ h w)).

  (* T7. type_Const *)
  - intros Γ cst u decl wfΓ isdecl hcons Γ' h w.
    exact (type_Const Σ Γ' cst u decl w isdecl hcons).

  (* T8. type_Ind *)
  - intros Γ ind u mdecl idecl wfΓ isdecl hcons Γ' h w.
    exact (type_Ind Σ Γ' ind u mdecl idecl w isdecl hcons).

  (* T9. type_Construct *)
  - intros Γ ind i u mdecl idecl cdecl wfΓ isdecl hcons Γ' h w.
    exact (type_Construct Σ Γ' ind i u mdecl idecl cdecl w isdecl hcons).

  (* T10. type_Case *)
  - intros Γ ci p c brs indices ps mdecl idecl predctx ptm isdecl Hpret IHpret
      Hc IHc Hside Hbrty Γ' h w.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    destruct (wfl_cc wfpctx h w) as [wp' hp'].
    eapply type_Case.
    + exact isdecl.
    + exact (IHpret _ hp' wp').
    + exact (IHc _ h w).
    + exact (csc_cc Hside h w).
    + exact (cbt_cc Hbrty h w).

  (* T11. type_Proj *)
  - intros Γ pr c u mdecl idecl cdecl pdecl args sp isdecl hc ihc e hs ihs Γ' h w.
    exact (type_Proj Σ Γ' pr c u mdecl idecl cdecl pdecl args sp isdecl
             (ihc _ h w) e (ihs _ h w)).

  (* T12. type_Fix *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix Γ' h w.
    destruct (wfl_cc wffixctx h w) as [wf' h'].
    eapply type_Fix.
    + exact w.
    + eapply fix_guard_context_cumulativity; [exact (cumul_ctx_pb_undec h)|exact guard].
    + exact hdecl.
    + exact (all_on_def_type_cc hmfixt h w).
    + exact (all_on_def_body_cc hmfixb h' wf').
    + exact wffix.

  (* T13. type_CoFix *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wfcofix Γ' h w.
    destruct (wfl_cc wffixctx h w) as [wf' h'].
    eapply type_CoFix.
    + exact w.
    + eapply cofix_guard_context_cumulativity; [exact (cumul_ctx_pb_undec h)|exact guard].
    + exact hdecl.
    + exact (all_on_def_type_cc hmfixt h w).
    + exact (all_on_def_body_cc hmfixb h' wf').
    + exact wfcofix.

  (* T14. type_Cumul *)
  - intros Γ t A B s ht iht hB ihB cum icum Γ' h w.
    exact (type_Cumul Σ Γ' t A B s (iht _ h w) (ihB _ h w) (icum _ h w)).

  (* ---------------------------------------------------------------- *)
  (* C1. cumul_Trans *)
  - intros Γ pb t u v A hclΓ c1 ic1 c2 ic2 Γ' h w.
    eapply cumul_Trans.
    + exact (wf_local_closed_context (Σ := Σ) w).
    + exact (ic1 _ h w).
    + exact (ic2 _ h w).

  (* C2. cumul_Sym *)
  - intros Γ pb t u A c ic Γ' h w.
    eapply cumul_Sym. exact (ic _ h w).

  (* C3. cumul_Refl *)
  - intros Γ pb t A ht iht Γ' h w.
    eapply cumul_Refl. exact (iht _ h w).

  (* C4. cumul_Cumul *)
  - intros Γ pb t u A B s c1 ic1 hB ihB c2 ic2 Γ' h w.
    eapply cumul_Cumul.
    + exact (ic1 _ h w).
    + exact (ihB _ h w).
    + exact (ic2 _ h w).

  (* C5. cumul_Ind *)
  - intros Γ pb i u u' mdecl idecl wfΓ hdecl cu cu' hcmp Γ' h w.
    eapply cumul_Ind; [exact w|exact hdecl|exact cu|exact cu'|exact hcmp].

  (* C6. cumul_Construct *)
  - intros Γ pb i k u u' mdecl idecl cdecl wfΓ hdecl cu cu' hcmp Γ' h w.
    eapply cumul_Construct; [exact w|exact hdecl|exact cu|exact cu'|exact hcmp].

  (* C7. cumul_Sort *)
  - intros Γ pb s s' wfΓ hs hs' hcmp Γ' h w.
    eapply cumul_Sort; [exact w|exact hs|exact hs'|exact hcmp].

  (* C8. cumul_Const *)
  - intros Γ pb c decl u u' wfΓ hdecl cu cu' hcmp Γ' h w.
    eapply cumul_Const; [exact w|exact hdecl|exact cu|exact cu'|exact hcmp].

  (* C9. cumul_App *)
  - intros Γ pb t t' u u' na A B s hprod ihprod c1 ic1 c2 ic2 Γ' h w.
    eapply cumul_App.
    + exact (ihprod _ h w).
    + exact (ic1 _ h w).
    + exact (ic2 _ h w).

  (* C10. cumul_Lambda *)
  - intros Γ pb na na' ty ty' codom s s2 t t' eqna X c1 ic1 hcod ihcod c2 ic2
           Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na ty s)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na ty) h w (lift_sorting_forget_univ HA))
      as [wext hext].
    eapply cumul_Lambda.
    + exact eqna.
    + exact HA.
    + exact (ic1 _ h w).
    + exact (ihcod _ hext wext).
    + exact (ic2 _ hext wext).

  (* C11. cumul_Prod *)
  - intros Γ pb na na' a a' b b' s1 s2 eqna X c1 ic1 c2 ic2 Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na a s1)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na a) h w (lift_sorting_forget_univ HA))
      as [wext hext].
    eapply cumul_Prod.
    + exact eqna.
    + exact HA.
    + exact (ic1 _ h w).
    + exact (ic2 _ hext wext).

  (* C12. cumul_LetIn *)
  - intros Γ pb na na' t t' ty ty' codom s s2 u u' eqna X c1 ic1 c2 ic2
           hcod ihcod c3 ic3 Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ')
                   (Judge (Some t) ty (Some s) (Some na.(binder_relevance))))
      by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vdef na t ty) h w (lift_sorting_forget_univ HA))
      as [wext hext].
    eapply cumul_LetIn.
    + exact eqna.
    + exact HA.
    + exact (ic1 _ h w).
    + exact (ic2 _ h w).
    + exact (ihcod _ hext wext).
    + exact (ic3 _ hext wext).

  (* C13. cumul_Case *)
  - intros Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm'
      isdecl hret ihret Hside Hbrty hret' ihret' Hside' Hbrty'
      hp hcc ihcc hbrs Γ' h w.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    pose proof Hside' as Hside0'.
    destruct Hside0'
      as [eq_npars' wfp' cup' wfpctx' conv_pctx' isallowed' Her' ind_inst' iscof'].
    pose proof Hbrty as Hbrty0.
    destruct Hbrty0 as [wfbrs Hbrs].
    assert (hpeq : case_predicate_context ci.(ci_ind) mdecl idecl p
                 = PCUICCases.inst_case_predicate_context p)
      by exact (case_predicate_context_eq conv_pctx).
    destruct (wfl_cc wfpctx h w) as [wp' hp'].
    destruct (wfl_cc wfpctx' h w) as [wp2 hp2].
    assert (Allbr : All (fun br =>
              All_local_env (lift_typing1 cc_conj)
                (Γ ,,, inst_case_branch_context p br)) brs).
    { eapply All2i_All_right; [exact Hbrs|].
      intros i cdecl br (eqbctx & wfbrctx & _ & _).
      rewrite -(case_branch_context_eq (p := p) eqbctx).
      exact wfbrctx. }
    eapply cumul_Case.
    + exact isdecl.
    + exact (ihret _ hp' wp').
    + exact (csc_cc Hside h w).
    + exact (cbt_cc Hbrty h w).
    (* the three [p'] mirrors, transported the same way as their unprimed
       counterparts, plus the mirror scrutinee comparison *)
    + exact (ihret' _ hp2 wp2).
    + exact (csc_cc Hside' h w).
    + exact (cbt_cc Hbrty' h w).
    + refine (cumul_predicate_cc hp _ h w).
      rewrite -hpeq. exact wfpctx.
    + exact (ihcc _ h w).
    + exact (cumul_branches_cc Allbr hbrs h w).

  (* C14. cumul_Proj *)
  - intros Γ pb pr c c' u mdecl idecl cdecl pdecl args sp isdecl hlen hps ihps
      cc icc Γ' h w.
    eapply cumul_Proj;
      [exact isdecl|exact hlen|exact (ihps _ h w)|exact (icc _ h w)].

  (* C15. cumul_Fix *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
      wf1 wf2 hmf Γ' h w.
    destruct (wfl_cc wfc1 h w) as [w1 h1].
    destruct (wfl_cc wfc2 h w) as [w2 h2].
    eapply cumul_Fix.
    + exact hnth.
    + exact w.
    + eapply fix_guard_context_cumulativity; [exact (cumul_ctx_pb_undec h)|exact g1].
    + eapply fix_guard_context_cumulativity; [exact (cumul_ctx_pb_undec h)|exact g2].
    + exact (all_on_def_type_cc hty1 h w).
    + exact (all_on_def_body_cc hbod1 h1 w1).
    + exact (all_on_def_type_cc hty2 h w).
    + exact (all_on_def_body_cc hbod2 h2 w2).
    + exact wf1.
    + exact wf2.
    + exact (cumul_mfixpoint_cc wfc1 hmf h w).

  (* C16. cumul_CoFix *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
      wf1 wf2 hmf Γ' h w.
    destruct (wfl_cc wfc1 h w) as [w1 h1].
    destruct (wfl_cc wfc2 h w) as [w2 h2].
    eapply cumul_CoFix.
    + exact hnth.
    + exact w.
    + eapply cofix_guard_context_cumulativity; [exact (cumul_ctx_pb_undec h)|exact g1].
    + eapply cofix_guard_context_cumulativity; [exact (cumul_ctx_pb_undec h)|exact g2].
    + exact (all_on_def_type_cc hty1 h w).
    + exact (all_on_def_body_cc hbod1 h1 w1).
    + exact (all_on_def_type_cc hty2 h w).
    + exact (all_on_def_body_cc hbod2 h2 w2).
    + exact wf1.
    + exact wf2.
    + exact (cumul_mfixpoint_cc wfc1 hmf h w).

  (* C17. cumul_beta *)
  - intros Γ pb na A t a B sB X ht iht hB ihB ha iha Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass na A)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na A) h w HA) as [wext hext].
    eapply cumul_beta.
    + exact HA.
    + exact (iht _ hext wext).
    + exact (ihB _ hext wext).
    + exact (iha _ h w).

  (* C18. cumul_zeta *)
  - intros Γ pb na A t a B sB X ht iht hB ihB Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vdef na a A)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vdef na a A) h w HA) as [wext hext].
    eapply cumul_zeta.
    + exact HA.
    + exact (iht _ hext wext).
    + exact (ihB _ hext wext).

  (* C19. cumul_rel *)
  - intros Γ pb i body decl wfΓ hnth hbody Γ' h w.
    destruct (cumul_ctx_nth h hnth) as [decl' [hnth' hd]].
    assert (hlt : S i <= #|Γ'|)
      by (apply nth_error_Some_length in hnth'; lia).
    destruct (cumul_decls_type hd) as [s [hcum hty]].
    destruct (cumul_decls_body hd hbody) as [body' [hbody' hcb]].
    eapply cumul_Cumul.
    2: exact (cc_lift_typing w hlt hty).
    2: { eapply cumulSpec0_change_pb. exact (cc_lift_cumul w hlt hcum). }
    eapply cumul_Trans.
    + exact (wf_local_closed_context (Σ := Σ) w).
    + exact (cumul_rel typing Σ Γ' pb i body' decl' w hnth' hbody').
    + eapply cumul_Sym. eapply cumul_Sym.
      exact (cc_lift_cumul w hlt hcb).

  (* C20. cumul_iota_rel *)
  - intros Γ pb ci mdecl idecl cnum u args p ps brs br indices predctx ptm isdecl
      ht iht hrel hret ihret Hside Hbrty hnth hlen Γ' h w.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    destruct (wfl_cc wfpctx h w) as [wp' hp'].
    eapply cumul_iota_rel.
    + exact isdecl.
    + exact (iht _ h w).
    + exact (is_relevant_cc hrel h w).
    + exact (ihret _ hp' wp').
    + exact (csc_cc Hside h w).
    + exact (cbt_cc Hbrty h w).
    + exact hnth.
    + exact hlen.

  (* C21. cumul_iota_irrel.  Unlike its renaming and instantiation twins this
     case is PROVED, not parked: the terms do not move, so the
     [make_projections] encoding in the conclusion is the same term on both
     sides and no commutation lemma is needed.  The only work is the branch
     context of the 0-th branch, which [case_branch_typing] supplies at index
     0 through [All2i_nth_error]. *)
  - intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm isdecl helim
      hc ihc hirr hret ihret Hside Hbrty hcd hbr cbty hlift ihlift
      ci_br get_proj Γ' h w.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    pose proof Hbrty as Hbrty0.
    destruct Hbrty0 as [wfbrs Hbrs].
    destruct (wfl_cc wfpctx h w) as [wp' hp'].
    assert (wfcb : All_local_env (lift_typing1 cc_conj) (Γ ,,, cbty.1)).
    { pose proof (All2i_nth_error Hbrs hcd hbr) as hbr0.
      cbn in hbr0. destruct hbr0 as (_ & wfbrctx & _ & _). exact wfbrctx. }
    destruct (wfl_cc wfcb h w) as [wc' hc'].
    eapply cumul_iota_irrel.
    + exact isdecl.
    + exact helim.
    + exact (ihc _ h w).
    + exact (is_irrelevant_cc hirr h w).
    + exact (ihret _ hp' wp').
    + exact (csc_cc Hside h w).
    + exact (cbt_cc Hbrty h w).
    + exact hcd.
    + exact hbr.
    + exact (ihlift _ hc' wc').

  (* C22. cumul_fix *)
  - intros Γ pb mfix idx args narg fn arg Targ T ht iht hunf hcstr hnth
      harg iharg hrel Γ' h w.
    eapply cumul_fix.
    + exact (iht _ h w).
    + exact hunf.
    + exact hcstr.
    + exact hnth.
    + exact (iharg _ h w).
    + exact (is_relevant_cc hrel h w).

  (* C23. cumul_cofix_case *)
  - intros Γ pb ip p mfix idx args narg fn brs T ht iht hunf Γ' h w.
    eapply cumul_cofix_case; [exact (iht _ h w)|exact hunf].

  (* C24. cumul_cofix_proj *)
  - intros Γ pb pr mfix idx args narg fn T ht iht hunf Γ' h w.
    eapply cumul_cofix_proj; [exact (iht _ h w)|exact hunf].

  (* C25. cumul_delta *)
  - intros Γ pb c decl body isdecl u ht iht hbody Γ' h w.
    eapply cumul_delta; [exact isdecl|exact (iht _ h w)|exact hbody].

  (* C26. cumul_proj *)
  - intros Γ pb pr args u arg T ht iht hnth Γ' h w.
    eapply cumul_proj; [exact (iht _ h w)|exact hnth].

  (* C27. cumul_PI *)
  - intros Γ pb t u A ht iht hu ihu hirr Γ' h w.
    eapply cumul_PI.
    + exact (iht _ h w).
    + exact (ihu _ h w).
    + exact (is_irrelevant_cc hirr h w).

  (* C28. cumul_η_fun *)
  - intros Γ pb na t u A B X ht iht hu ihu c ic Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass na A)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na A) h w HA) as [wext hext].
    eapply cumul_η_fun.
    + exact HA.
    + exact (iht _ h w).
    + exact (ihu _ h w).
    + exact (ic _ hext wext).

  (* C29. cumul_η_record *)
  - intros Γ pb t u pr mdecl idecl cdecl pdecl univ args isdecl ind ht iht hu ihu
      nargs build_record get_proj c ic Γ' h w.
    eapply cumul_η_record; tea.
    + exact (iht _ h w).
    + exact (ihu _ h w).
    + exact (ic _ h w).
Qed.

(** ** The convenient corollaries *)

Lemma context_cumulativity_typing {Γ Γ' t T} :
  cumul_ctx Σ Γ' Γ ->
  wf_local Σ Γ' ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Γ' |- t : T.
Proof using wfΣ.
  intros h w ht.
  exact (fst typing_cumulSpec0_context_cumulativity _ _ _ ht _ h w).
Qed.

Lemma context_cumulativity_cumulSpec0 {Γ Γ' pb t u A} :
  cumul_ctx Σ Γ' Γ ->
  wf_local Σ Γ' ->
  @cumulSpec0 cf typing Σ Γ pb t u A ->
  @cumulSpec0 cf typing Σ Γ' pb t u A.
Proof using wfΣ.
  intros h w hc.
  exact (snd typing_cumulSpec0_context_cumulativity _ _ _ _ _ hc _ h w).
Qed.

(** The [Conv] specialisations. *)

Lemma context_conversion_typing {Γ Γ' t T} :
  conv_ctx Σ Γ' Γ ->
  wf_local Σ Γ' ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Γ' |- t : T.
Proof using wfΣ.
  intro h. exact (context_cumulativity_typing (conv_ctx_cumul_ctx h)).
Qed.

Lemma context_conversion_cumulSpec0 {Γ Γ' pb t u A} :
  conv_ctx Σ Γ' Γ ->
  wf_local Σ Γ' ->
  @cumulSpec0 cf typing Σ Γ pb t u A ->
  @cumulSpec0 cf typing Σ Γ' pb t u A.
Proof using wfΣ.
  intro h. exact (context_cumulativity_cumulSpec0 (conv_ctx_cumul_ctx h)).
Qed.

(** The [wf_local] transport clients need: a context extension that is well
    formed over [Γ] is well formed over any [Γ'] below it, and the relation
    extends to it.  Both halves are returned because a client that transports
    a judgement living under [Ξ] needs the extended relation as well. *)
Lemma context_cumulativity_wf_local {Γ Γ' Ξ} :
  cumul_ctx Σ Γ' Γ ->
  wf_local Σ Γ' ->
  wf_local Σ (Γ ,,, Ξ) ->
  (wf_local Σ (Γ' ,,, Ξ) × cumul_ctx Σ (Γ' ,,, Ξ) (Γ ,,, Ξ))%type.
Proof using wfΣ.
  intros h w wΞ.
  eapply All_local_env_app_inv in wΞ as [_ wΞ].
  induction Ξ as [|d Ξ ih] in wΞ |- *.
  - split; [exact w|exact h].
  - apply All_local_rel_tip in wΞ as [wΞ hj].
    destruct (ih wΞ) as [w' h'].
    assert (hj' : lift_typing0 (typing Σ (Γ' ,,, Ξ)) (j_decl d)).
    { eapply lift_typing_impl; [exact hj|].
      intros t T ht. exact (context_cumulativity_typing h' w' ht). }
    exact (cc_snoc_all h' w' hj').
Qed.

(** ** The same transports for a client that has PLAIN derivations

    [ctx_inst_cc], [csc_cc] and [cbt_cc] above take the CONJOINED predicate
    the induction hands over, so they serve that induction and nothing else.
    These three are the same transports for a client that has the derivations
    at [Γ] and the context relation, and nothing more; they go through
    [context_cumulativity_typing] and [context_cumulativity_wf_local], which
    are theorems by this point.  Typing/PCUICUnivInstanceCongr.v needs them at
    [cumul_Case]'s MIRROR premises, which arrive at the [u'] instance of the
    context while the rule states them at the [u] one.  Section 124 of
    TO_REVIEW.md. *)

Lemma ctx_inst_cumul_ctx {Γ Γ' args Ξ} :
  ctx_inst (typing Σ) Γ args Ξ ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  ctx_inst (typing Σ) Γ' args Ξ.
Proof using wfΣ.
  intros X h w.
  induction X as [|na t i inst Ξ' Hty X ih|na b t inst Ξ' X ih]; constructor.
  - exact (context_cumulativity_typing h w Hty).
  - exact ih.
  - exact ih.
Qed.

Lemma csc_cumul_ctx {Γ Γ' ci p ps mdecl idecl indices predctx} :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    indices predctx ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ' ci p ps mdecl idecl
    indices predctx.
Proof using wfΣ.
  intros [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof] h w.
  econstructor; tea.
  - exact (fst (context_cumulativity_wf_local h w wfpctx)).
  - exact (ctx_inst_cumul_ctx ind_inst h w).
Qed.

Lemma cbt_cumul_ctx {Γ Γ' ci p ps mdecl idecl ptm brs} :
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    ptm brs ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ' ci p ps mdecl idecl
    ptm brs.
Proof using wfΣ.
  intros [wfbrs Hbrs] h w.
  econstructor; [exact wfbrs|].
  eapply All2i_impl; [exact Hbrs|].
  intros i cdecl br (eqbctx & wfbrctx & hbod & hbty).
  destruct (context_cumulativity_wf_local h w wfbrctx) as [w' h'].
  split; [exact eqbctx|].
  split; [exact w'|].
  split; [exact (context_cumulativity_typing h' w' hbod)
         |exact (context_cumulativity_typing h' w' hbty)].
Qed.

End ContextConversion.
