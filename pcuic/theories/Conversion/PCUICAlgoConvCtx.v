(* Distributed under the terms of the MIT license. *)
(** * (O12) The algorithmic conversion is stable under context conversion.

    This is the last named ingredient of (O4): moving the body premise of
    [cd_eta_fun] from [Γ ,, vass na A] to [Γ ,, vass na' A'] when type
    conversion rebuilds that rule at a convertible product.

    ** The hypotheses, and why each is there

    - [cumul_ctx Σ Δ Γ], the DECORATED relation of
      Typing/PCUICContextConversionTyp.v.  Every rule of the four judgements
      carries typing derivations, and [context_cumulativity_typing], which is
      what moves those, consumes the decorated relation and nothing weaker.
    - [wf_local Σ Δ], for the same reason.
    - [ctx_bodies_eq Δ Γ], because the strategy is context sensitive at
      [wh_rel], which unfolds the body stored at a variable, and [whne_tRel]
      is blocked exactly when there is none.  The types may move, which is
      what the client needs; only the bodies are pinned.  [cd_eta_fun] extends
      by a [vass], so this costs it nothing. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICGuardCondition
     PCUICRenameTyp PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICNormalLegacy PCUICAlgoConv.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section ContextConversion.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.


(** The three hypotheses, bundled: they always travel together and always
    extend together. *)
Record ctx_change (Δ Γ : context) : Type := mk_ctx_change {
  cch_cumul : cumul_ctx Σ Δ Γ;
  cch_wf : wf_local Σ Δ;
  cch_bodies : ctx_bodies_eq Δ Γ }.

Arguments cch_cumul {Δ Γ}.
Arguments cch_wf {Δ Γ}.
Arguments cch_bodies {Δ Γ}.

Lemma ctx_change_refl {Γ} : wf_local Σ Γ -> ctx_change Γ Γ.
Proof using Type.
  intro w. split; [now apply cumul_ctx_pb_refl|exact w|apply ctx_bodies_eq_refl].
Qed.

(** Extending by a declaration that is well formed over the TARGET.  This is
    the step [cd_Prod], [cd_eta_fun] and the [tCase] premises take. *)
Lemma ctx_change_snoc {Δ Γ decl} :
  ctx_change Δ Γ ->
  lift_typing0 (typing Σ Δ) (j_decl decl) ->
  ctx_change (Δ ,, decl) (Γ ,, decl).
Proof using Type.
  intros [hc hw hb] hj.
  destruct (cc_snoc_all hc hw hj) as [w' h'].
  split; [exact h'|exact w'|now apply ctx_bodies_eq_snoc].
Qed.

(** Extending by a whole context that is well formed over the SOURCE; the
    declarations are carried over by [context_cumulativity_wf_local]. *)
Lemma ctx_change_app {Δ Γ Ξ} :
  ctx_change Δ Γ -> wf_local Σ (Γ ,,, Ξ) -> ctx_change (Δ ,,, Ξ) (Γ ,,, Ξ).
Proof using wfΣ.
  intros [hc hw hb] wΞ.
  destruct (context_cumulativity_wf_local hc hw wΞ) as [w' h'].
  split; [exact h'|exact w'|now apply ctx_bodies_eq_app].
Qed.

(** The per-premise transports.  Typings and judgements go by
    [context_cumulativity_typing]; normal forms and strategy steps by the
    lemmas of Conversion/PCUICNormalLegacy.v. *)

Lemma ty_cc {Δ Γ t T} : ctx_change Δ Γ -> Σ ;;; Γ |- t : T -> Σ ;;; Δ |- t : T.
Proof using wfΣ.
  intros [hc hw _] h. exact (context_cumulativity_typing hc hw h).
Qed.

Lemma lt_ccx {Δ Γ j} :
  ctx_change Δ Γ -> lift_typing0 (typing Σ Γ) j -> lift_typing0 (typing Σ Δ) j.
Proof using wfΣ.
  intros h X. eapply lift_typing_impl; [exact X|].
  intros t T ht. exact (ty_cc h ht).
Qed.

Lemma is_rel_cc {Δ Γ A} :
  ctx_change Δ Γ -> is_relevant typing Σ Γ A -> is_relevant typing Σ Δ A.
Proof using wfΣ.
  intros h (s & hs & hr). exists s. split; [exact (ty_cc h hs)|exact hr].
Qed.

Lemma is_irrel_cc {Δ Γ A} :
  ctx_change Δ Γ -> is_irrelevant typing Σ Γ A -> is_irrelevant typing Σ Δ A.
Proof using wfΣ.
  intros h (s & hs & hr). exists s. split; [exact (ty_cc h hs)|exact hr].
Qed.

Lemma whred1_cc {Δ Γ t v} :
  ctx_change Δ Γ -> Σ ;;; Γ |- t ⇝w v -> Σ ;;; Δ |- t ⇝w v.
Proof using wfΣ.
  intros [hc hw hb] h. exact (whred1_ctx hc hw hb h).
Qed.

Lemma whnf_cc {Δ Γ t} : ctx_change Δ Γ -> whnf Σ Γ t -> whnf Σ Δ t.
Proof using wfΣ.
  intros [hc hw hb] h. exact (whnf_ctx hc hw hb h). Qed.

Lemma whne_cc {Δ Γ t} : ctx_change Δ Γ -> whne Σ Γ t -> whne Σ Δ t.
Proof using wfΣ.
  intros [hc hw hb] h. exact (whne_ctx hc hw hb h). Qed.

Lemma red_typed_cc {Δ Γ A t u} :
  ctx_change Δ Γ ->
  red_typed typing Σ Γ A t u -> red_typed typing Σ Δ A t u.
Proof using wfΣ.
  intro h. induction 1 as [t ht|t v u ht r _ ih].
  - apply red_typed_refl. exact (ty_cc h ht).
  - eapply red_typed_step; [exact (ty_cc h ht)|exact (whred1_cc h r)|exact ih].
Qed.

(** ** The nested premises: the two [tCase] records and the fixpoint ones *)

Lemma ctx_inst_ccx {Δ Γ args Ξ} :
  ctx_change Δ Γ -> ctx_inst (typing Σ) Γ args Ξ -> ctx_inst (typing Σ) Δ args Ξ.
Proof using wfΣ.
  intro h. induction 1; constructor; auto.
  match goal with ht : typing Σ Γ _ _ |- _ => exact (ty_cc h ht) end.
Qed.

Lemma csc_ccx {Δ Γ ci p ps mdecl idecl indices predctx} :
  ctx_change Δ Γ ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Δ ci p ps mdecl idecl indices predctx.
Proof using wfΣ.
  intros h [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  econstructor; tea.
  - exact (ctx_change_app h wfpctx).(cch_wf).
  - exact (ctx_inst_ccx h ind_inst).
Qed.

Lemma cbt_ccx {Δ Γ ci p ps mdecl idecl ptm brs} :
  ctx_change Δ Γ ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Δ ci p ps mdecl idecl ptm brs.
Proof using wfΣ.
  intros h [wfbrs Hbrs].
  econstructor; [exact wfbrs|].
  eapply All2i_impl; [exact Hbrs|].
  intros i cdecl br (eqbctx & wfbrctx & hbod & hbty).
  split; [exact eqbctx|].
  split; [exact (ctx_change_app h wfbrctx).(cch_wf)|].
  split; [exact (ty_cc (ctx_change_app h wfbrctx) hbod)
         |exact (ty_cc (ctx_change_app h wfbrctx) hbty)].
Qed.

(** The two [tCase] records state their contexts as [case_predicate_context]
    and [case_branch_context], while [cumul_predicate] and [cumul_branches]
    state them as [inst_case_predicate_context] and
    [inst_case_branch_context].  [case_predicate_context_eq] and
    [case_branch_context_eq] (Typing/PCUICRenameTyp.v) say the two are equal,
    given exactly the fields the records carry.  These read the [wf_local] of
    the second form off the first. *)
Lemma csc_wf_inst_predctx {Γ ci p ps mdecl idecl indices} :
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  wf_local Σ (Γ ,,, inst_case_predicate_context p).
Proof using Type.
  intros [_ _ _ wfpctx conv_pctx _ _ _ _].
  now rewrite (case_predicate_context_eq conv_pctx) in wfpctx.
Qed.

Lemma cbt_wf_inst_brctx {Γ ci p ps mdecl idecl ptm brs} :
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  All (fun br => wf_local Σ (Γ ,,, inst_case_branch_context p br)) brs.
Proof using Type.
  intros [_ Hbrs].
  induction Hbrs as [|i cdecl br l l' hd _ ih]; [constructor|].
  constructor; [|exact ih].
  destruct hd as (eqbctx & wfbrctx & _ & _).
  rewrite case_branch_type_fst in wfbrctx.
  now rewrite (case_branch_context_eq eqbctx) in wfbrctx.
Qed.

Lemma all_on_def_type_ccx {Δ Γ mfix} :
  ctx_change Δ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Δ) mfix.
Proof using wfΣ.
  intros h H. eapply All_impl; [exact H|].
  intros d Hd. unfold on_def_type in *. exact (lt_ccx h Hd).
Qed.

Lemma all_on_def_body_ccx {Δ Γ types mfix} :
  ctx_change Δ Γ -> wf_local Σ (Γ ,,, types) ->
  All (on_def_body (lift_typing1 (typing Σ)) types Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) types Δ) mfix.
Proof using wfΣ.
  intros h wt H. eapply All_impl; [exact H|].
  intros d Hd. unfold on_def_body in *.
  exact (lt_ccx (ctx_change_app h wt) Hd).
Qed.

(* ========================================================================== *)
(** * (O12), over all four judgements at once                                 *)
(* ========================================================================== *)

Lemma conv_ctx_change_all Γ pb :
  (forall t u A, Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
     forall Δ, ctx_change Δ Γ -> Σ ;;; Δ ⊢ t ≤A[pb] u : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ≤D[pb] u : A ->
     forall Δ, ctx_change Δ Γ -> Σ ;;; Δ ⊢ t ≤D[pb] u : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~N[pb] u ▹ A ->
     forall Δ, ctx_change Δ Γ -> Σ ;;; Δ ⊢ t ~N[pb] u ▹ A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~W[pb] u ▹ A ->
     forall Δ, ctx_change Δ Γ -> Σ ;;; Δ ⊢ t ~W[pb] u ▹ A).
Proof using wfΣ.
  revert Γ pb.
  apply (conv_mutrect cf typing Σ
    (fun Γ pb t u A _ => forall Δ, ctx_change Δ Γ -> Σ ;;; Δ ⊢ t ≤A[pb] u : A)
    (fun Γ pb t u A _ => forall Δ, ctx_change Δ Γ -> Σ ;;; Δ ⊢ t ≤D[pb] u : A)
    (fun Γ pb t u A _ => forall Δ, ctx_change Δ Γ -> Σ ;;; Δ ⊢ t ~N[pb] u ▹ A)
    (fun Γ pb t u A _ => forall Δ, ctx_change Δ Γ -> Σ ;;; Δ ⊢ t ~W[pb] u ▹ A)).

  (* --- cc_red --------------------------------------------------------- *)
  - intros Γ pb t u A B t' u' s hA rA wB rt wt ru wu hd IH Δ h.
    eapply cc_red.
    + exact (ty_cc h hA).
    + exact (red_typed_cc h rA).
    + exact (whnf_cc h wB).
    + exact (red_typed_cc h rt).
    + exact (whnf_cc h wt).
    + exact (red_typed_cc h ru).
    + exact (whnf_cc h wu).
    + exact (IH _ h).

  (* --- cd_ne ---------------------------------------------------------- *)
  - intros Γ pb t u A M ht hu hne hnt hnu c IH Δ h.
    eapply cd_ne;
      [exact (ty_cc h ht)|exact (ty_cc h hu)|exact (whne_cc h hne)
      |exact (whne_cc h hnt)|exact (whne_cc h hnu)|exact (IH _ h)].

  (* --- cd_ne_type ----------------------------------------------------- *)
  - intros Γ pb t u s M ht hu hnt hnu c IH Δ h.
    eapply cd_ne_type;
      [exact (ty_cc h ht)|exact (ty_cc h hu)
      |exact (whne_cc h hnt)|exact (whne_cc h hnu)|exact (IH _ h)].

  (* --- cd_ne_ind ------------------------------------------------------ *)
  - intros Γ pb t u i univ args M ht hu hnt hnu c IH Δ h.
    eapply cd_ne_ind;
      [exact (ty_cc h ht)|exact (ty_cc h hu)
      |exact (whne_cc h hnt)|exact (whne_cc h hnu)|exact (IH _ h)].

  (* --- cd_PI ---------------------------------------------------------- *)
  - intros Γ pb t u A ht hu hi Δ h.
    eapply cd_PI; [exact (ty_cc h ht)|exact (ty_cc h hu)|exact (is_irrel_cc h hi)].

  (* --- cd_eta_fun ----------------------------------------------------- *)
  - intros Γ pb na t u A B hj ht hu wt wu c IH Δ h.
    eapply cd_eta_fun.
    + exact (lt_ccx h hj).
    + exact (ty_cc h ht).
    + exact (ty_cc h hu).
    + exact (whnf_cc h wt).
    + exact (whnf_cc h wu).
    + apply IH. exact (ctx_change_snoc (decl := vass na A) h (lt_ccx h hj)).

  (* --- cd_eta_record -------------------------------------------------- *)
  - intros Γ pb t u p mdecl idecl cdecl pdecl univ args hd ind nargs
      hlen ht hu wt wu a IHa Δ h.
    eapply cd_eta_record; tea.
    + exact (ty_cc h ht).
    + exact (ty_cc h hu).
    + exact (whnf_cc h wt).
    + exact (whnf_cc h wu).
    + eapply Alli_all_impl; [exact IHa|]. intros i x r X. exact (X _ h).

  (* --- cd_Sort -------------------------------------------------------- *)
  - intros Γ pb s s' S wfΓ ws ws' wS cs cS Δ h.
    eapply cd_Sort; tea. exact h.(cch_wf).

  (* --- cd_Prod -------------------------------------------------------- *)
  - intros Γ pb na na' a a' b b' s1 s2 S hna hj hj' wP wS cS ca IHa cb IHb Δ h.
    eapply cd_Prod.
    + exact hna.
    + exact (lt_ccx h hj).
    + exact (lt_ccx h hj').
    + exact wP.
    + exact wS.
    + exact cS.
    + exact (IHa _ h).
    + apply IHb.
      exact (ctx_change_snoc (decl := vass na a) h
               (lift_sorting_forget_univ (lt_ccx h hj))).

  (* --- cd_Ind.  The spine premise is a [conv_spine], so it moves by
         [conv_spine_all_move]: the comparisons by their induction
         hypotheses, and the per-argument sorting of the head's telescope by
         [ty_cc], the same transport the two typing premises use. ---------- *)
  - intros Γ pb i u u' s S args args' mdecl idecl wfΓ hdecl hc hc' hu sp IHsp
      ws wS cS ht ht' Δ h.
    eapply cd_Ind with (s := s) (S := S); tea.
    + exact h.(cch_wf).
    + refine (conv_spine_all_move IHsp _ _).
      * intros x y z r X. exact (X _ h).
      * intros x y hx. exact (ty_cc h hx).
    + exact (ty_cc h ht).
    + exact (ty_cc h ht').

  (* --- cd_Construct --------------------------------------------------- *)
  - intros Γ pb i k u u' A T s args args' mdecl idecl cdecl wfΓ hdecl hc hc' hu
      sp IHsp hA hre IHre ht ht' Δ h.
    eapply cd_Construct with (T := T) (s := s); tea.
    + exact h.(cch_wf).
    + refine (conv_spine_all_move IHsp _ _).
      * intros x y z r X. exact (X _ h).
      * intros x y hx. exact (ty_cc h hx).
    + exact (ty_cc h hA).
    + exact (IHre _ h).
    + exact (ty_cc h ht).
    + exact (ty_cc h ht').

  (* --- cd_CoFix ------------------------------------------------------- *)
  - intros Γ pb mfix mfix' idx decl A s hnth wfΓ hg hg' ht hb ht' hb' wf wf'
      hcm IHcm hAs hre IHre Δ h.
    (* same well-formedness of the two cofixpoint contexts as at [cn_Fix] *)
    assert (wfx : wf_local Σ (Γ ,,, fix_context mfix)).
    { pose proof (hd := nth_error_all hnth hb).
      unfold on_def_body in hd. destruct hd as [_ (sx & hs & _)].
      exact (typing_wf_local hs). }
    assert (wfx' : wf_local Σ (Γ ,,, fix_context mfix')).
    { destruct (All2_nth_error_Some _ _ hcm hnth) as (d' & hnth' & _).
      pose proof (hd := nth_error_all hnth' hb').
      unfold on_def_body in hd. destruct hd as [_ (sx & hs & _)].
      exact (typing_wf_local hs). }
    eapply cd_CoFix; tea.
    + exact h.(cch_wf).
    + eapply guard_context_cumulativity;
        [exact (cumul_ctx_pb_undec h.(cch_cumul))|exact hg].
    + eapply guard_context_cumulativity;
        [exact (cumul_ctx_pb_undec h.(cch_cumul))|exact hg'].
    + exact (all_on_def_type_ccx h ht).
    + exact (all_on_def_body_ccx h wfx hb).
    + exact (all_on_def_type_ccx h ht').
    + exact (all_on_def_body_ccx h wfx' hb').
    + eapply All2_all_impl; [exact IHcm|].
      intros d d' r X. destruct X as [sx _ praw plift].
      destruct plift as [hty IHty hrest IHrest].
      destruct IHrest as [hbod IHbod hr _].
      exists sx. split; [exact (IHty _ h)|].
      split; [exact (IHbod _ (ctx_change_app h wfx))|exact hr].
    + exact (ty_cc h hAs).
    + exact (IHre _ h).

  (* --- cn_Rel --------------------------------------------------------- *)
  - intros Γ pb n A ht Δ h. eapply cn_Rel. exact (ty_cc h ht).

  (* --- cn_Const ------------------------------------------------------- *)
  - intros Γ pb c decl u u' wfΓ hdecl hc hc' hu Δ h.
    eapply cn_Const; tea. exact h.(cch_wf).

  (* --- cn_App --------------------------------------------------------- *)
  - intros Γ pb t t' a a' na A B s hprod ht IHt ha IHa hne hne' Δ h.
    eapply cn_App;
      [exact (ty_cc h hprod)|exact (IHt _ h)|exact (IHa _ h)
      |exact (whne_cc h hne)|exact (whne_cc h hne')].

  (* --- cn_Case -------------------------------------------------------- *)
  - intros Γ pb ci p p' pty ps c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm'
      hdecl hrel hret hside hbrty hret' hside' hbrty' hp IHp hc IHc hc2 IHc2 hbrs IHbrs Δ h.
    (* the predicate context, in the form [cumul_predicate] states it *)
    pose proof (csc_wf_inst_predctx hside) as wpred.
    pose proof (cbt_wf_inst_brctx hbrty) as wbrs.
    (* and in the form [cn_Case]'s own typing premise states it *)
    assert (wpctx : wf_local Σ (Γ ,,, predctx))
      by (destruct hside as [_ _ _ w _ _ _ _ _]; exact w).
    pose proof (csc_wf_inst_predctx hside') as wpred'.
    assert (wpctx' : wf_local Σ (Γ ,,, predctx'))
      by (destruct hside' as [_ _ _ w _ _ _ _ _]; exact w).
    eapply cn_Case; tea.
    + exact (ty_cc (ctx_change_app h wpctx) hret).
    + exact (csc_ccx h hside).
    + exact (cbt_ccx h hbrty).
    + exact (ty_cc (ctx_change_app h wpctx') hret').
    + exact (csc_ccx h hside').
    + exact (cbt_ccx h hbrty').
    + (* cumul_predicate *)
      destruct IHp as [hpars IHpars hrest IHrest].
      destruct IHrest as [huniv _ hrest2 IHrest2].
      destruct IHrest2 as [hctx _ hret2 IHret2].
      refine (_, (huniv, (hctx, IHret2 _ (ctx_change_app h wpred)))).
      eapply All3_all_impl; [exact IHpars|]. intros x y z r X. exact (X _ h).
    + exact (IHc _ h).
    + (* the scrutinee mirror premise, transported the same way *)
      exact (IHc2 _ h).
    + (* cumul_branches *)
      unfold cumul_branches, cumul_branch in *.
      clear hbrty hbrty'. revert wbrs. induction IHbrs; intro wbrs.
      * constructor.
      * depelim wbrs. constructor; [|now apply IHIHbrs].
        destruct p0 as [eqb _ hbod IHbod].
        split; [exact eqb|exact (IHbod _ (ctx_change_app h a0))].

  (* --- cn_Proj -------------------------------------------------------- *)
  - intros Γ pb p c c' u mdecl idecl cdecl pdecl args sp hdecl hlen hsp hc IHc
      Δ h.
    eapply cn_Proj;
      [exact hdecl|exact hlen|exact (ty_cc h hsp)|exact (IHc _ h)].

  (* --- cn_Fix --------------------------------------------------------- *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ hg hg' ht hb ht' hb' wf wf' hcm IHcm
      Δ h.
    (* the two fixpoint contexts are well formed, from the bodies' own
       judgements; [hnth] is what makes the mfixpoints non-empty *)
    assert (wfx : wf_local Σ (Γ ,,, fix_context mfix)).
    { pose proof (hd := nth_error_all hnth hb).
      unfold on_def_body in hd. destruct hd as [_ (sx & hs & _)].
      exact (typing_wf_local hs). }
    assert (wfx' : wf_local Σ (Γ ,,, fix_context mfix')).
    { destruct (All2_nth_error_Some _ _ hcm hnth) as (d' & hnth' & _).
      pose proof (hd := nth_error_all hnth' hb').
      unfold on_def_body in hd. destruct hd as [_ (sx & hs & _)].
      exact (typing_wf_local hs). }
    eapply cn_Fix; tea.
    + exact h.(cch_wf).
    + eapply guard_context_cumulativity;
        [exact (cumul_ctx_pb_undec h.(cch_cumul))|exact hg].
    + eapply guard_context_cumulativity;
        [exact (cumul_ctx_pb_undec h.(cch_cumul))|exact hg'].
    + exact (all_on_def_type_ccx h ht).
    + exact (all_on_def_body_ccx h wfx hb).
    + exact (all_on_def_type_ccx h ht').
    + exact (all_on_def_body_ccx h wfx' hb').
    + eapply All2_all_impl; [exact IHcm|].
      (* [existT_all] takes four arguments, the witness, its lifting, the
         payload and ITS lifting; the lifting is the fourth. *)
      intros d d' r X. destruct X as [sx _ praw plift].
      destruct plift as [hty IHty hrest IHrest].
      destruct IHrest as [hbod IHbod hr _].
      exists sx. split; [exact (IHty _ h)|].
      split; [exact (IHbod _ (ctx_change_app h wfx))|exact hr].

  (* --- cn_CoFix ----------------------------------------------------- *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ hg hg' ht hb ht' hb' wf wf' hcm IHcm
      Δ h.
    (* the two fixpoint contexts are well formed, from the bodies' own
       judgements; [hnth] is what makes the mfixpoints non-empty *)
    assert (wfx : wf_local Σ (Γ ,,, fix_context mfix)).
    { pose proof (hd := nth_error_all hnth hb).
      unfold on_def_body in hd. destruct hd as [_ (sx & hs & _)].
      exact (typing_wf_local hs). }
    assert (wfx' : wf_local Σ (Γ ,,, fix_context mfix')).
    { destruct (All2_nth_error_Some _ _ hcm hnth) as (d' & hnth' & _).
      pose proof (hd := nth_error_all hnth' hb').
      unfold on_def_body in hd. destruct hd as [_ (sx & hs & _)].
      exact (typing_wf_local hs). }
    eapply cn_CoFix; tea.
    + exact h.(cch_wf).
    + eapply guard_context_cumulativity;
        [exact (cumul_ctx_pb_undec h.(cch_cumul))|exact hg].
    + eapply guard_context_cumulativity;
        [exact (cumul_ctx_pb_undec h.(cch_cumul))|exact hg'].
    + exact (all_on_def_type_ccx h ht).
    + exact (all_on_def_body_ccx h wfx hb).
    + exact (all_on_def_type_ccx h ht').
    + exact (all_on_def_body_ccx h wfx' hb').
    + eapply All2_all_impl; [exact IHcm|].
      (* [existT_all] takes four arguments, the witness, its lifting, the
         payload and ITS lifting; the lifting is the fourth. *)
      intros d d' r X. destruct X as [sx _ praw plift].
      destruct plift as [hty IHty hrest IHrest].
      destruct IHrest as [hbod IHbod hr _].
      exists sx. split; [exact (IHty _ h)|].
      split; [exact (IHbod _ (ctx_change_app h wfx))|exact hr].

  (* --- cnw_red -------------------------------------------------------- *)
  - intros Γ pb t u A B s c IH hA rA wB Δ h.
    eapply cnw_red;
      [exact (IH _ h)|exact (ty_cc h hA)|exact (red_typed_cc h rA)
      |exact (whnf_cc h wB)].
Qed.

(** (O12), verbatim. *)
Theorem conv_ctx_change {Γ Δ pb t u A} :
  cumul_ctx Σ Δ Γ -> wf_local Σ Δ -> ctx_bodies_eq Δ Γ ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Δ ⊢ t ≤A[pb] u : A.
Proof using wfΣ.
  intros hc hw hb d.
  exact ((conv_ctx_change_all Γ pb).1 t u A d Δ (mk_ctx_change _ _ hc hw hb)).
Qed.

(** The form (O4) meets: the two contexts differ in one assumption.  The
    judgement for the new domain is taken whole rather than as a bare typing,
    because it also carries the relevance the binder stores, and [cd_Prod],
    which is where the client gets it, carries exactly that. *)
Corollary conv_ctx_vass {Γ na na' A A' s pb t u B} :
  wf_local Σ Γ ->
  eq_binder_annot na na' ->
  lift_typing0 (typing Σ Γ) (j_vass na' A') ->
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ ⊢ A' ≤S[Conv] A : tSort s ->
  Σ ;;; Γ ,, vass na A ⊢ t ≤A[pb] u : B ->
  Σ ;;; Γ ,, vass na' A' ⊢ t ≤A[pb] u : B.
Proof using wfΣ.
  intros w hna hj hA hcum d.
  eapply conv_ctx_change; [| | |exact d].
  - constructor; [now apply cumul_ctx_pb_refl|].
    eapply all_decls_alpha_vass; [now symmetry|].
    split; [eapply cumulSpec0_change_pb; exact hcum|exact hA].
  - now apply All_local_env_snoc.
  - apply ctx_bodies_eq_snoc; [apply ctx_bodies_eq_refl|reflexivity].
Qed.

End ContextConversion.
