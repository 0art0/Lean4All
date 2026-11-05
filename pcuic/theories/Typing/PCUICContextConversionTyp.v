(* Distributed under the terms of the MIT license. *)
(** Simultaneous context conversion for typing and typed conversion. Terms
   remain fixed; the induction transports their typings and conversions
   through each context extension. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases
  PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv
  PCUICClosed PCUICEquality PCUICOnFreeVars PCUICGuardSpecification
  PCUICCumulativitySpec PCUICCumulSize PCUICWfUniverses
  PCUICWeakeningEnvConv PCUICWeakeningEnvTyp PCUICClosedConv PCUICClosedTyp
  PCUICRenameConv PCUICRenameTyp PCUICWeakeningConv PCUICWeakeningTyp.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Set Equations With UIP.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(* Decorate context conversion with right-hand typing witnesses so it can
   transport typing premises declaration by declaration. *)
Definition cumul_typed `{cf : checker_flags} {gc : GuardChecker}
  (Σ : global_env_ext) (Γ : context) pb (t u A : term) : Type :=
  ((@cumulSpec0 cf gc typing Σ Γ pb t u A) × (Σ ;;; Γ |- u : A))%type.

Definition cumul_ctx_pb `{cf : checker_flags} {gc : GuardChecker} pb (Σ : global_env_ext) (Γ' Γ : context) : Type :=
  cumul_pb_context (@cumul_typed cf gc) cmp_decl_sort pb Σ Γ' Γ.

Abbreviation cumul_ctx Σ Γ' Γ := (cumul_ctx_pb Cumul Σ Γ' Γ).
Abbreviation conv_ctx Σ Γ' Γ := (cumul_ctx_pb Conv Σ Γ' Γ).

Section ContextRelation.
Context {cf : checker_flags} {gc : GuardChecker}.
Context {Σ : global_env_ext}.

(** Forgetting the typing decoration; this is the relation
    [PCUICGuardSpecification.guard_context_cumulativity] asks for. *)
Lemma cumul_ctx_pb_undec {pb Γ' Γ} :
  cumul_ctx_pb pb Σ Γ' Γ -> cumul_pb_context (@cumulSpec0 cf gc typing) cmp_decl_sort pb Σ Γ' Γ.
Proof using Type.
  intro h. eapply All2_fold_impl; [exact h|].
  intros Δ Δ' d d' hd.
  eapply All_decls_alpha_pb_impl; [|exact hd].
  now intros ? ? ? ? [].
Qed.

(** The two projections out of one related declaration pair. *)
Lemma cumul_decls_type {pb Δ d d'} :
  All_decls_alpha_pb pb (compare_sort Σ Conv) (cumul_typed Σ Δ) d d' ->
  ∑ s, ((@cumulSpec0 cf gc typing Σ Δ pb d.(decl_type) d'.(decl_type) (tSort s))
        × (Σ ;;; Δ |- d'.(decl_type) : tSort s))%type.
Proof using Type.
  destruct 1; cbn; exists s; exact eqt.
Qed.

Lemma cumul_decls_body {pb Δ d d' body} :
  All_decls_alpha_pb pb (compare_sort Σ Conv) (cumul_typed Σ Δ) d d' ->
  d'.(decl_body) = Some body ->
  ∑ body', ((d.(decl_body) = Some body')
            × (@cumulSpec0 cf gc typing Σ Δ Conv body' body d.(decl_type)))%type.
Proof using Type.
  destruct 1; cbn; intro e; [discriminate e|].
  noconf e. exists b. split; [reflexivity|exact eqb.1].
Qed.

(** Reflexivity on a well-formed context, and the one-declaration extension it
    is built from. *)
Lemma cumul_pb_decls_refl {pb Δ decl} :
  lift_typing0 (typing Σ Δ) (j_decl_s decl (Some decl.(decl_sort))) ->
  All_decls_alpha_pb pb (compare_sort Σ Conv) (cumul_typed Σ Δ) decl decl.
Proof using Type.
  (* the declaration records the sort its two types are compared at, and
     [wf_local] types it AT that sort, so the judgement's universe field pins
     the sort the typing hands back *)
  destruct decl as [na [b|] ty ds]; intros (Htm & s & Hty & [[e _]]); cbn in *;
    subst s.
  - eapply all_decls_alpha_vdef.
    + reflexivity.
    + reflexivity.
    + split; [now apply cumul_spec_refl|exact Htm].
    + split; [now apply cumul_spec_refl|exact Hty].
  - eapply all_decls_alpha_vass.
    + reflexivity.
    + reflexivity.
    + split; [now apply cumul_spec_refl|exact Hty].
Qed.

Lemma cumul_ctx_pb_refl {pb Γ} : wf_local Σ Γ -> cumul_ctx_pb pb Σ Γ Γ.
Proof using Type.
  induction 1 as [|Γ0 na s ty wfΓ0 ih hj|Γ0 na s b ty wfΓ0 ih hj];
    constructor; try assumption.
  - exact (cumul_pb_decls_refl (decl := vass na s ty) hj).
  - exact (cumul_pb_decls_refl (decl := vdef na s b ty) hj).
Qed.

(** The [Conv] specialisation: a converted context is in particular a
    cumulative one. *)
Lemma conv_ctx_cumul_ctx {Γ' Γ} : conv_ctx Σ Γ' Γ -> cumul_ctx Σ Γ' Γ.
Proof using Type.
  intro h. eapply All2_fold_impl; [exact h|].
  intros Δ Δ' d d' hd. destruct hd as [na na' t t' s s' eqna eqs eqt
                                      |na na' b t b' t' s s' eqna eqs eqb eqt].
  - eapply all_decls_alpha_vass; [exact eqna|exact eqs|].
    split; [|exact eqt.2].
    eapply cumul_Sym, cumul_Sym; exact eqt.1.
  - eapply all_decls_alpha_vdef; [exact eqna|exact eqs|exact eqb|].
    split; [|exact eqt.2].
    eapply cumul_Sym, cumul_Sym; exact eqt.1.
Qed.

End ContextRelation.

(* ========================================================================= *)
(** * Context conversion for typing and for typed conversion                 *)
(* ========================================================================= *)

Section ContextConversion.

Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Two declarations a context relation pairs record sorts that are equal
    under the constraints and need not be identical, so a judgement stated at
    one of them has to be moved to the other.  [cumul_Sort] is what moves it,
    and both sorts are well formed because each declaration is typed at its
    own in the context it comes from. *)
(** [compare_sort Σ Conv] is [eq_sort Σ], but the tactics that look an
    instance up by the goal's head do not see through the [conv_pb] match, so
    the two uses below are spelled out. *)
Lemma compare_sort_Conv_sym {s s'} :
  compare_sort Σ Conv s s' -> compare_sort Σ Conv s' s.
Proof using Type. cbn. intro h. now symmetry. Qed.

Lemma compare_sort_Conv_trans {s s' s''} :
  compare_sort Σ Conv s s' -> compare_sort Σ Conv s' s'' ->
  compare_sort Σ Conv s s''.
Proof using Type. intros h h'. eapply compare_sort_trans; eassumption. Qed.

Lemma typing_sort_move {Γ t s s'} :
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  wf_local Σ Γ -> Σ ;;; Γ |- t : tSort s -> Σ ;;; Γ |- t : tSort s'.
Proof using Type.
  intros ws ws' cs hw ht.
  eapply type_Conv; [exact ht|now apply type_Sort|now apply cumul_Sort].
Qed.

Lemma cumul_sort_move {Γ pb t u s s'} :
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  wf_local Σ Γ -> cumulSpec0 typing Σ Γ pb t u (tSort s) ->
  cumulSpec0 typing Σ Γ pb t u (tSort s').
Proof using Type.
  intros ws ws' cs hw c.
  eapply cumul_Cumul; [exact c|now apply type_Sort|now apply cumul_Sort].
Qed.

(** The typing and conversion motives keep terms fixed, so neither needs a
   context-closedness invariant. *)

Definition cc_typing_pred (Γ : context) (t A : term) : Type :=
  forall Γ', cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' -> Σ ;;; Γ' |- t : A.

Definition cc_cumul_pred (Γ : context) pb (t u A : term) : Type :=
  forall Γ', cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
    @cumulSpec0 cf gc typing Σ Γ' pb t u A.

Abbreviation cc_conj :=
  (fun Γ t T => ((Σ ;;; Γ |- t : T) × cc_typing_pred Γ t T)%type).

Abbreviation cc_cconj :=
  (fun Γ pb t u A =>
     ((@cumulSpec0 cf gc typing Σ Γ pb t u A) × cc_cumul_pred Γ pb t u A)%type).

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
  lift_typing0 (typing Σ Γ') (j_decl_s decl (Some decl.(decl_sort))) ->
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
Proof using wfΣ gc.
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
  induction X as [|na s t i inst Ξ' Hty X ih|na s b t inst Ξ' X ih]; constructor.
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

(** ** The two [tCase] side-condition records *)

Lemma csc_cc {Γ Γ' ci p ps mdecl idecl indices predctx} :
  case_side_conditions
    (fun _ Δ => All_local_env (lift_typing1 cc_conj) Δ)
    (fun (_ : global_env_ext) Δ t T => cc_conj Δ t T)
    Σ Γ ci p ps mdecl idecl indices predctx ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ' ci p ps mdecl idecl
    indices predctx.
Proof using wfΣ gc.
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
Proof using wfΣ gc.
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

Lemma cumul_ctx_inst_cc {Γ Γ' inst inst' Δ} :
  cumul_ctx_inst (fun Δ0 => cc_cconj Δ0 Conv) Γ inst inst' Δ ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  cumul_ctx_inst (fun Δ0 t u A => @cumulSpec0 cf gc typing Σ Δ0 Conv t u A)
    Γ' inst inst' Δ.
Proof using wfΣ gc.
  intros X h w. refine (cumul_ctx_inst_impl X _).
  intros t u A r. exact (r.2 _ h w).
Qed.

Lemma cumul_predicate_cc {Γ Γ' p p' ptel ps} :
  cumul_predicate (fun Δ => cc_cconj Δ Conv) (compare_universe Σ Conv) Γ p p' ptel ps ->
  All_local_env (lift_typing1 cc_conj) (Γ ,,, PCUICCases.inst_case_predicate_context p) ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  cumul_predicate (fun Δ t u A => @cumulSpec0 cf gc typing Σ Δ Conv t u A)
    (compare_universe Σ Conv) Γ' p p' ptel ps.
Proof using wfΣ gc.
  intros [hpars [huniv [hctx [hret ihret]]]] wfp h w.
  destruct (wfl_cc wfp h w) as [w' h'].
  exact (cumul_ctx_inst_cc hpars h w, (huniv, (hctx, ihret _ h' w'))).
Qed.

Lemma cumul_branches_cc {Γ Γ' p brs brs' typs} :
  All (fun br =>
        All_local_env (lift_typing1 cc_conj) (Γ ,,, inst_case_branch_context p br)) brs ->
  cumul_branches (fun Δ => cc_cconj Δ Conv) Γ p brs brs' typs ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  cumul_branches (fun Δ t u A => @cumulSpec0 cf gc typing Σ Δ Conv t u A) Γ' p brs brs' typs.
Proof using wfΣ gc.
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
  cumul_mfixpoint (fun Δ => cc_cconj Δ Conv) (compare_sort Σ Conv) Γ mfix mfix' ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  cumul_mfixpoint (fun Δ t u A => @cumulSpec0 cf gc typing Σ Δ Conv t u A)
    (compare_sort Σ Conv) Γ' mfix mfix'.
Proof using wfΣ gc.
  intros wff X h w.
  destruct (wfl_cc wff h w) as [w' h'].
  eapply All2_impl; [exact X|].
  (* a definition records the sort of its type, so the comparison shares that
     sort instead of quantifying one *)
  intros d d' [[cty icty] [[cbod icbod] [hrarg [hname hsort]]]].
  exact (icty _ h w, (icbod _ h' w', (hrarg, (hname, hsort)))).
Qed.

(** Transport a referenced declaration through context conversion. *)

Lemma cc_lift_typing {Γ' n t T} :
  wf_local Σ Γ' -> n <= #|Γ'| ->
  Σ ;;; skipn n Γ' |- t : T ->
  Σ ;;; Γ' |- lift0 n t : lift0 n T.
Proof using wfΣ gc gcc positivity_stable.
  intros w hn ht.
  rw -(firstn_skipn n Γ') in w |- *.
  eapply weakening_length; tea.
  rw length_firstn; lia.
Qed.

Lemma cc_lift_cumul {Γ' n pb M N A} :
  wf_local Σ Γ' -> n <= #|Γ'| ->
  @cumulSpec0 cf gc typing Σ (skipn n Γ') pb M N A ->
  @cumulSpec0 cf gc typing Σ Γ' pb (lift0 n M) (lift0 n N) (lift0 n A).
Proof using wfΣ gc gcc positivity_stable.
  intros w hn hc.
  assert (hcl : is_closed_context (skipn n Γ'))
    by exact (wf_local_closed_context (All_local_env_skipn n w)).
  assert (e : n = #|firstn n Γ'|) by (rw length_firstn; lia).
  rw -(firstn_skipn n Γ') in w |- *.
  rw {3 4 5}e.
  exact (weakening_cumulSpec0_0 w hcl hc).
Qed.

Lemma cumul_ctx_nth {Γ Γ' n decl} :
  cumul_ctx Σ Γ' Γ -> nth_error Γ n = Some decl ->
  ∑ decl', ((nth_error Γ' n = Some decl')
            × All_decls_alpha_pb Cumul (compare_sort Σ Conv)
                (cumul_typed Σ (skipn (S n) Γ')) decl' decl)%type.
Proof using Type.
  intros h e.
  destruct (All2_fold_nth_r h e) as [decl' [hnth [_ hd]]].
  exists decl'. split; [exact hnth|exact hd].
Qed.

(** ** The simultaneous induction *)

(** The fixpoint and cofixpoint cases of the induction differ only in the
    rule and its guard lemma. *)
Ltac cc_fix_typing rule guard_cc :=
  intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix Γ' h w;
  destruct (wfl_cc wffixctx h w) as [wf' h'];
  eapply rule;
  [ exact w
  | eapply guard_cc; [exact (cumul_ctx_pb_undec h)|exact guard]
  | exact hdecl
  | exact (all_on_def_type_cc hmfixt h w)
  | exact (all_on_def_body_cc hmfixb h' wf')
  | exact wffix ].

Ltac cc_fix_cumul rule guard_cc :=
  intros Γ pb mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
    wf1 wf2 hmf Γ' h w;
  destruct (wfl_cc wfc1 h w) as [w1 h1];
  destruct (wfl_cc wfc2 h w) as [w2 h2];
  eapply rule;
  [ exact hnth
  | exact w
  | eapply guard_cc; [exact (cumul_ctx_pb_undec h)|exact g1]
  | eapply guard_cc; [exact (cumul_ctx_pb_undec h)|exact g2]
  | exact (all_on_def_type_cc hty1 h w)
  | exact (all_on_def_body_cc hbod1 h1 w1)
  | exact (all_on_def_type_cc hty2 h w)
  | exact (all_on_def_body_cc hbod2 h2 w2)
  | exact wf1
  | exact wf2
  | exact (cumul_mfixpoint_cc wfc1 hmf h w) ].

Lemma typing_cumulSpec0_context_cumulativity :
  (forall Γ t A, Σ ;;; Γ |- t : A -> cc_typing_pred Γ t A)
  × (forall Γ pb t u A, @cumulSpec0 cf gc typing Σ Γ pb t u A -> cc_cumul_pred Γ pb t u A).
Proof using wfΣ gc gcc positivity_stable.
  apply (typing_cumulSpec0_ind Σ cc_typing_pred cc_cumul_pred).

  (* ---------------------------------------------------------------- *)
  (* T1. type_Rel *)
  - intros Γ n decl wfΓ hnth Γ' h w.
    destruct (cumul_ctx_nth h hnth) as [decl' [hnth' hd]].
    assert (hlt : S n <= #|Γ'|)
      by (apply nth_error_Some_length in hnth'; lia).
    destruct (cumul_decls_type hd) as [s [hcum hty]].
    eapply type_Conv.
    + exact (type_Rel Σ Γ' n decl' w hnth').
    + exact (cc_lift_typing w hlt hty).
    + eapply cumulSpec0_change_pb. exact (cc_lift_cumul w hlt hcum).

  (* T2. type_Sort *)
  - intros Γ s wfΓ hs Γ' h w.
    exact (type_Sort Σ Γ' s w hs).

  (* T3. type_Prod *)
  - intros Γ na A B s1 s2 X hB ihB Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na A s1)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na s1 A) h w HA) as [wext hext].
    exact (type_Prod Σ Γ' na A B s1 s2 HA (ihB _ hext wext)).

  (* T4. type_Lambda: the node records the sorts of its domain and codomain,
     and the codomain is typed as well as the body *)
  - intros Γ na A t B s1 s2 X hB ihB ht iht Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na A s1)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na s1 A) h w HA) as [wext hext].
    exact (type_Lambda Σ Γ' na A t B s1 s2 HA (ihB _ hext wext) (iht _ hext wext)).

  (* T5. type_LetIn: the let is typed by its zeta reduct, and it sorts the
     body's type, which the node records *)
  - intros Γ na b B t A s sA X hA ihA ht iht Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ')
                   (Judge (Some b) B (Some s) (Some na.(binder_relevance))))
      by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vdef na s b B) h w HA) as [wext hext].
    exact (type_LetIn Σ Γ' na b B t A s sA HA (ihA _ hext wext)
             (iht _ hext wext)).

  (* T6. type_App.  The domain's premise is the BINDER's judgement, which is
     what rebuilds the context the codomain is typed in. *)
  - intros Γ t na A B sA sB u X hB ihB ht iht hu ihu Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na A sA)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na sA A) h w HA) as [wext hext].
    exact (type_App Σ Γ' t na A B sA sB u HA (ihB _ hext wext)
             (iht _ h w) (ihu _ h w)).

  (* T7. type_Const *)
  - intros Γ cst u decl wfΓ isdecl hcons Γ' h w.
    exact (type_Const Σ Γ' cst u decl w isdecl hcons).

  (* T8. type_Ind: a saturated node, so the rule walks its arguments *)
  - intros Γ ind u args mdecl idecl wfΓ isdecl hcons ind_inst Γ' h w.
    exact (type_Ind Σ Γ' ind u args mdecl idecl w isdecl hcons
             (ctx_inst_cc ind_inst h w)).

  (* T9. type_Construct *)
  - intros Γ ind i u args mdecl idecl cdecl wfΓ isdecl hcons ctxi Γ' h w.
    exact (type_Construct Σ Γ' ind i u args mdecl idecl cdecl w isdecl hcons
             (ctx_inst_cc ctxi h w)).

  (* T10. type_Case *)
  - intros Γ ci p c brs indices ps mdecl idecl predctx ptm isdecl Hpret IHpret
      Hc IHc Hside Hbrty Hres IHres Γ' h w.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    destruct (wfl_cc wfpctx h w) as [wp' hp'].
    eapply type_Case.
    + exact isdecl.
    + exact (IHpret _ hp' wp').
    + exact (IHc _ h w).
    + exact (csc_cc Hside h w).
    + exact (cbt_cc Hbrty h w).
    + exact (IHres _ h w).

  (* T11. type_Proj.  The node's parameters are walked, as at T8 and T9. *)
  - intros Γ pr c u mdecl idecl cdecl pdecl args sp isdecl cu hc ihc e hpars hs
      ihs hcompat Γ' h w.
    exact (type_Proj Σ Γ' pr c u mdecl idecl cdecl pdecl args sp isdecl cu
             (ihc _ h w) e (ctx_inst_cc hpars h w) (ihs _ h w) hcompat).

  (* T12. type_Fix *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix hobs Γ' h w.
    destruct (wfl_cc wffixctx h w) as [wf' h'].
    eapply type_Fix.
    + exact w.
    + eapply fix_guard_context_cumulativity; [exact (cumul_ctx_pb_undec h)|exact guard].
    + exact hdecl.
    + exact (all_on_def_type_cc hmfixt h w).
    + exact (all_on_def_body_cc hmfixb h' wf').
    + exact wffix.
    + eapply All_impl; [exact hobs|]. intros ob [[_ ih] [_ ihs]]. exact (ih _ h w, ihs _ h w).

  (* T13. type_CoFix *)
  - cc_fix_typing type_CoFix cofix_guard_context_cumulativity.

  (* T13b. type_Prim *)
  - intros Γ p prim_ty cdecl wfΓ hprim hdecl hinv hp Γ' h w.
    eapply type_Prim; [exact w|exact hprim|exact hdecl|exact hinv|].
    destruct hp as [i|f|s|a wfl [_ ihty] [_ ihdef] hvals].
    1-3: constructor.
    constructor.
    + exact wfl.
    + exact (ihty _ h w).
    + exact (ihdef _ h w).
    + eapply All_impl; [exact hvals|]. intros x [_ ih]. exact (ih _ h w).

  (* T14. type_Conv *)
  - intros Γ t A B s ht iht hB ihB cum icum Γ' h w.
    exact (type_Conv Σ Γ' t A B s (iht _ h w) (ihB _ h w) (icum _ h w)).

  (* T15-T17. the lift rules *)
  - intros Γ A s s' hA ihA hws hle Γ' h w.
    eapply type_Up; [exact (ihA _ h w)|exact hws|exact hle].
  - intros Γ t A s s' ht iht hA ihA hws hle Γ' h w.
    eapply type_Raise; [exact (iht _ h w)|exact (ihA _ h w)|exact hws|exact hle].
  - intros Γ t A s s' ht iht hA ihA hws hle Γ' h w.
    eapply type_Lower; [exact (iht _ h w)|exact (ihA _ h w)|exact hws|exact hle].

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

  (* C5. cumul_Ind: a saturated node, so the two argument lists are compared *)
  - intros Γ pb i u u' args args' mdecl idecl wfΓ hdecl cu cu' hcmp hargs Γ' h w.
    eapply cumul_Ind; [exact w|exact hdecl|exact cu|exact cu'|exact hcmp
                      |exact (cumul_ctx_inst_cc hargs h w)].

  (* C6. cumul_Construct *)
  - intros Γ pb i k u u' args args' mdecl idecl cdecl wfΓ hdecl cu cu' hcmp hargs
      Γ' h w.
    eapply cumul_Construct; [exact w|exact hdecl|exact cu|exact cu'|exact hcmp
                            |exact (cumul_ctx_inst_cc hargs h w)].

  (* C7. cumul_Sort *)
  - intros Γ pb s s' wfΓ hs hs' hcmp Γ' h w.
    eapply cumul_Sort; [exact w|exact hs|exact hs'|exact hcmp].

  (* C8. cumul_Const *)
  - intros Γ pb c decl u u' wfΓ hdecl cu cu' hcmp Γ' h w.
    eapply cumul_Const; [exact w|exact hdecl|exact cu|exact cu'|exact hcmp].

  (* C9. cumul_App.  Each field the node duplicates is compared, and the
     binder's judgement is what rebuilds the context the codomains live in. *)
  - intros Γ pb na na' t t' u u' A A' B B' sA sA' sB sB' eqna esA wsA esB wsB X cA icA cB icB ct ict cu icu
           Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na A sA)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na sA A) h w HA) as [wext hext].
    eapply cumul_App.
    + exact eqna.
    + exact esA.
    + exact wsA.
    + exact esB.
    + exact wsB.
    + exact HA.
    + exact (icA _ h w).
    + exact (icB _ hext wext).
    + exact (ict _ h w).
    + exact (icu _ h w).

  (* C10. cumul_Lambda *)
  - intros Γ pb na na' ty ty' codom codom' s s' s2 s2' t t' eqna es ws es2 ws2 X cty icty ccod iccod
           ct ict Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na ty s)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na s ty) h w HA) as [wext hext].
    eapply cumul_Lambda.
    + exact eqna.
    + exact es.
    + exact ws.
    + exact es2.
    + exact ws2.
    + exact HA.
    + exact (icty _ h w).
    + exact (iccod _ hext wext).
    + exact (ict _ hext wext).

  (* C11. cumul_Prod *)
  - intros Γ pb na na' a a' b b' s1 s1' s2 s2' eqna es1 ws1 es2 ws2 X c1 ic1 c2 ic2 Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na a s1)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na s1 a) h w HA) as [wext hext].
    eapply cumul_Prod.
    + exact eqna.
    + exact es1.
    + exact ws1.
    + exact es2.
    + exact ws2.
    + exact HA.
    + exact (ic1 _ h w).
    + exact (ic2 _ hext wext).

  (* C12. cumul_LetIn *)
  - intros Γ pb na na' t t' ty ty' codom codom' s s' s2 u u' eqna es ws X c1 ic1 c2 ic2
           hcod ihcod c3 ic3 Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ')
                   (Judge (Some t) ty (Some s) (Some na.(binder_relevance))))
      by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vdef na s t ty) h w HA) as [wext hext].
    eapply cumul_LetIn.
    + exact eqna.
    + exact es.
    + exact ws.
    + exact HA.
    + exact (ic1 _ h w).
    + exact (ic2 _ h w).
    + exact (ihcod _ hext wext).
    + exact (ic3 _ hext wext).

  (* C13. cumul_Case *)
  - intros Γ pb ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm'
      isdecl hsort hret ihret Hside Hbrty hres ihres hret' ihret' Hside' Hbrty'
      hp hcc ihcc hbrs hright ihrigh Γ' h w.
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
      rw -(case_branch_context_eq (p := p) eqbctx).
      exact wfbrctx. }
    eapply cumul_Case.
    + exact isdecl.
    + exact hsort.
    + exact (ihret _ hp' wp').
    + exact (csc_cc Hside h w).
    + exact (cbt_cc Hbrty h w).
    + exact (ihres _ h w).
    (* the three [p'] mirrors, transported the same way as their unprimed
       counterparts, plus the mirror scrutinee comparison *)
    + exact (ihret' _ hp2 wp2).
    + exact (csc_cc Hside' h w).
    + exact (cbt_cc Hbrty' h w).
    + refine (cumul_predicate_cc hp _ h w).
      rw -hpeq. exact wfpctx.
    + exact (ihcc _ h w).
    + exact (cumul_branches_cc Allbr hbrs h w).
    + exact (ihrigh _ h w).

  (* C14. cumul_Proj: the node's parameters are compared along the declared
     parameters *)
  - intros Γ pb pr c c' u u' mdecl idecl cdecl pdecl args args' sp sp' isdecl
      esp wsp eui cu cu' hlen hps ihps hargs cc icc hcompat Γ' h w.
    eapply cumul_Proj;
      [exact isdecl|exact esp|exact wsp|exact eui|exact cu|exact cu'|exact hlen
      |exact (ihps _ h w)|exact (cumul_ctx_inst_cc hargs h w)|exact (icc _ h w)
      |exact hcompat].

  (* C15. cumul_Fix *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
      wf1 wf2 hmf hob1 hob2 Γ' h w.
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
    + eapply All_impl; [exact hob1|]. intros ob [[_ ih] [_ ihs]]. exact (ih _ h w, ihs _ h w).
    + eapply All_impl; [exact hob2|]. intros ob [[_ ih] [_ ihs]]. exact (ih _ h w, ihs _ h w).

  (* C16. cumul_CoFix *)
  - cc_fix_cumul cumul_CoFix cofix_guard_context_cumulativity.

  (* C16b. cumul_Prim *)
  - intros Γ pb p p' prim_ty cdecl wfΓ hprim hdecl hinv hp hp' hps Γ' h w.
    assert (hyps : forall q, primitive_typing_hyps (fun _ => cc_conj) Σ Γ q ->
                             primitive_typing_hyps typing Σ Γ' q).
    { intros q [i|f|s|a wfl [_ ihty] [_ ihdef] hvals].
      1-3: constructor.
      constructor.
      + exact wfl.
      + exact (ihty _ h w).
      + exact (ihdef _ h w).
      + eapply All_impl; [exact hvals|]. intros x [_ ih]. exact (ih _ h w). }
    eapply cumul_Prim; [exact w|exact hprim|exact hdecl|exact hinv|exact (hyps _ hp)|exact (hyps _ hp')|].
    destruct hps as [i|fl|st|a a' hu [_ ihty] [_ ihdef] hvals].
    1-3: constructor.
    constructor.
    + exact hu.
    + exact (ihty _ h w).
    + exact (ihdef _ h w).
    + eapply All2_impl; [exact hvals|]. intros x y [_ ih]. exact (ih _ h w).

  (* C17. cumul_beta *)
  - intros Γ pb na A t a B sA sB na' A' B' sA' sB' X hB ihB ht iht ha iha hl ihl Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na A sA)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na sA A) h w HA) as [wext hext].
    eapply cumul_beta.
    + exact HA.
    + exact (ihB _ hext wext).
    + exact (iht _ hext wext).
    + exact (iha _ h w).
    + exact (ihl _ h w).

  (* C18. cumul_zeta *)
  - intros Γ pb na A t a B sA sB X ht iht hB ihB Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ')
                   (Judge (Some a) A (Some sA) (Some na.(binder_relevance))))
      by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vdef na sA a A) h w HA) as [wext hext].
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

  (* C20. cumul_iota_rel: the scrutinee is a constructor NODE, so the rule
     carries the walk over its arguments and the equation pinning its type *)
  - intros Γ pb ci mdecl idecl cdecl cnum u args p ps brs br indices predctx ptm
      isdecl hui hindrel ht iht hrel hnthc ctxi enode hret ihret Hside Hbrty hres ihres hnth hlen
      Γ' h w.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    destruct (wfl_cc wfpctx h w) as [wp' hp'].
    eapply cumul_iota_rel.
    + exact isdecl.
    + exact hui.
    + exact hindrel.
    + exact (iht _ h w).
    + exact (is_relevant_cc hrel h w).
    + exact hnthc.
    + exact (ctx_inst_cc ctxi h w).
    + exact enode.
    + exact (ihret _ hp' wp').
    + exact (csc_cc Hside h w).
    + exact (cbt_cc Hbrty h w).
    + exact (ihres _ h w).
    + exact hnth.
    + exact hlen.

  (* The projection terms stay fixed under context conversion. Recover the
     unique branch's context at index zero using [All2i_nth_error]. *)
  - intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm isdecl hindrel helim hfields
      hc ihc hirr hret ihret Hside Hbrty hres ihres hcd hbr cbty hlift ihlift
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
    + exact hindrel.
    + exact helim.
    + exact hfields.
    + exact (ihc _ h w).
    + exact (is_irrelevant_cc hirr h w).
    + exact (ihret _ hp' wp').
    + exact (csc_cc Hside h w).
    + exact (cbt_cc Hbrty h w).
    + exact (ihres _ h w).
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

  (* C23. cumul_cofix_proj *)
  - intros Γ pb pr u pars sp mfix idx args narg fn T ht iht hred ihred hunf Γ' h w.
    eapply cumul_cofix_proj; [exact (iht _ h w)|exact (ihred _ h w)|exact hunf].

  (* C24. cumul_delta *)
  - intros Γ pb c decl body isdecl u ht iht hbody Γ' h w.
    eapply cumul_delta; [exact isdecl|exact (iht _ h w)|exact hbody].

  (* C25. cumul_proj: as at [cumul_iota_rel] *)
  - intros Γ pb pr u pars sp mdecl idecl cdecl pdecl args u' arg T ht iht harg iharg hnth
      declp ctxi enode Γ' h w.
    eapply cumul_proj;
      [exact (iht _ h w)|exact (iharg _ h w)|exact hnth|exact declp
      |exact (ctx_inst_cc ctxi h w)|exact enode].

  (* C26. cumul_quot_lift: both sides are typed as wholes *)
  - intros Γ pb lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
      hlift hkind hmk hmkkind hnode hfa hm3 hq ihq hrel ht iht hu ihu Γ' h w.
    eapply cumul_quot_lift;
      [exact hlift|exact hkind|exact hmk|exact hmkkind|exact hnode|exact hfa|exact hm3
      |exact (ihq _ h w)|exact (is_relevant_cc hrel h w)
      |exact (iht _ h w)|exact (ihu _ h w)].

  (* C27. cumul_quot_ind *)
  - intros Γ pb ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
      hind hkind hmk hmkkind hnode hfa hq ihq hrel ht iht hu ihu Γ' h w.
    eapply cumul_quot_ind;
      [exact hind|exact hkind|exact hmk|exact hmkkind|exact hnode|exact hfa
      |exact (ihq _ h w)|exact (is_relevant_cc hrel h w)
      |exact (iht _ h w)|exact (ihu _ h w)].

  (* C28. cumul_PI *)
  - intros Γ pb t u A ht iht hu ihu hirr Γ' h w.
    eapply cumul_PI.
    + exact (iht _ h w).
    + exact (ihu _ h w).
    + exact (is_irrelevant_cc hirr h w).

  (* C29. cumul_η_fun *)
  - intros Γ pb na t u A B sA sB X hB ihB ht iht hu ihu c ic Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na A sA)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na sA A) h w HA) as [wext hext].
    eapply cumul_η_fun.
    + exact HA.
    + exact (ihB _ hext wext).
    + exact (iht _ h w).
    + exact (ihu _ h w).
    + exact (ic _ hext wext).

  (* C30. cumul_η_record *)
  - intros Γ pb t u ind mdecl idecl cdecl univ args isdecl heta ht iht hu ihu
      c ic Γ' h w.
    eapply cumul_η_record; tea.
    + exact (iht _ h w).
    + exact (ihu _ h w).
    + exact (ic _ h w).

  (* C31-C36. the lift rules *)
  - intros Γ pb t u A s s' c ic hA ihA hws hle Γ' h w.
    eapply cumul_Raise; [exact (ic _ h w)|exact (ihA _ h w)|exact hws|exact hle].
  - intros Γ pb t u A s s' c ic hA ihA hws hle Γ' h w.
    eapply cumul_Lower; [exact (ic _ h w)|exact (ihA _ h w)|exact hws|exact hle].
  - intros Γ pb A A' s s' t t' w1 w2 w3 w4 e1 e2 l1 l2 c ic Γ' h w.
    eapply cumul_Up; tea. exact (ic _ h w).
  - intros Γ pb A s s' hA ihA hws hc Γ' h w.
    eapply cumul_up_refl; tea. exact (ihA _ h w).
  - intros Γ pb A s s' s'' hA ihA w1 w2 l1 l2 Γ' h w.
    eapply cumul_up_up; tea. exact (ihA _ h w).
  - intros Γ pb na A B sA sB s' X hB ihB hws hle Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na A sA)) by exact (lt_cc X h w).
    destruct (cc_snoc_all (decl := vass na sA A) h w HA) as [wext hext].
    eapply cumul_up_Prod; tea. exact (ihB _ hext wext).
  - intros Γ pb na A B s1 s1' s2 X hB ihB hB' ihB' w1 w2 l Γ' h w.
    assert (HA : lift_typing0 (typing Σ Γ') (j_vass_s na A s1)) by exact (lt_cc X h w).
    pose proof (lift_typing_vass_up (Σ := Σ) HA w1 l) as HA'.
    destruct (cc_snoc_all (decl := vass na s1 A) h w HA) as [wext hext].
    destruct (cc_snoc_all (decl := vass na s1' (tUp s1 s1' A)) h w HA') as [wext' hext'].
    eapply cumul_up_dom; [exact HA|exact (ihB _ hext wext)|exact (ihB' _ hext' wext')|exact w1|exact w2|exact l].

  (* C38-C40. the match return and block type lift rules *)
  - intros Γ pb ci p c brs s' T hw hl ht iht hu ihu Γ' h w.
    eapply cumul_case_up; [exact hw|exact hl|exact (iht _ h w)|exact (ihu _ h w)].
  - intros Γ pb mfix mfix' idx T ht iht hu ihu hm Γ' h w.
    eapply cumul_fix_up; [exact (iht _ h w)|exact (ihu _ h w)|].
    unfold cumul_mfixpoint_up in *. eapply All2_impl; [exact hm|].
    intros d d' [[cty icty] rest]. exact (icty _ h w, rest).
  - intros Γ pb mfix mfix' idx T ht iht hu ihu hm Γ' h w.
    eapply cumul_cofix_up; [exact (iht _ h w)|exact (ihu _ h w)|].
    unfold cumul_mfixpoint_up in *. eapply All2_impl; [exact hm|].
    intros d d' [[cty icty] rest]. exact (icty _ h w, rest).
Qed.

(** ** The convenient corollaries *)

Lemma context_cumulativity_typing {Γ Γ' t T} :
  cumul_ctx Σ Γ' Γ ->
  wf_local Σ Γ' ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Γ' |- t : T.
Proof using wfΣ gc gcc positivity_stable.
  intros h w ht.
  exact (fst typing_cumulSpec0_context_cumulativity _ _ _ ht _ h w).
Qed.

Lemma context_cumulativity_cumulSpec0 {Γ Γ' pb t u A} :
  cumul_ctx Σ Γ' Γ ->
  wf_local Σ Γ' ->
  @cumulSpec0 cf gc typing Σ Γ pb t u A ->
  @cumulSpec0 cf gc typing Σ Γ' pb t u A.
Proof using wfΣ gc gcc positivity_stable.
  intros h w hc.
  exact (snd typing_cumulSpec0_context_cumulativity _ _ _ _ _ hc _ h w).
Qed.

(** The [Conv] specialisations. *)

Lemma context_conversion_typing {Γ Γ' t T} :
  conv_ctx Σ Γ' Γ ->
  wf_local Σ Γ' ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Γ' |- t : T.
Proof using wfΣ gc gcc positivity_stable.
  intro h. exact (context_cumulativity_typing (conv_ctx_cumul_ctx h)).
Qed.

Lemma context_conversion_cumulSpec0 {Γ Γ' pb t u A} :
  conv_ctx Σ Γ' Γ ->
  wf_local Σ Γ' ->
  @cumulSpec0 cf gc typing Σ Γ pb t u A ->
  @cumulSpec0 cf gc typing Σ Γ' pb t u A.
Proof using wfΣ gc gcc positivity_stable.
  intro h. exact (context_cumulativity_cumulSpec0 (conv_ctx_cumul_ctx h)).
Qed.

(** Symmetry of context conversion.  A declaration comparison lives in the
    LEFT prefix, so exchanging the two contexts means both symmetrising each
    comparison and carrying it over to the other prefix, which is why the two
    contexts have to be well formed: the typing each comparison records is
    the one of the declaration that was on the right, and the other one has
    to be read off the context itself. *)
Lemma conv_ctx_sym {Γ Γ'} :
  wf_local Σ Γ -> wf_local Σ Γ' -> conv_ctx Σ Γ Γ' -> conv_ctx Σ Γ' Γ.
Proof using wfΣ gc gcc positivity_stable.
  intros hw hw' h. induction h as [|Δ Δ' d d' h ih hd].
  - constructor.
  - apply All_local_env_tip in hw as [hwΔ hjd].
    apply All_local_env_tip in hw' as [hwΔ' hjd'].
    pose proof (ihh := ih hwΔ hwΔ').
    constructor; [exact ihh|].
    destruct hd as [na na' t t' s s' eqna eqs [ct tt']
                   |na na' b t b' t' s s' eqna eqs [cb tb'] [ct tt']];
      cbn in hjd, hjd' |- *.
    (* The symmetric pair records the RIGHT declaration's sort on the left,
       so every judgement has to be carried from [s] to [s']. *)
    all: pose proof (ws := typing_wf_sort wfΣ (unlift_TypUniv hjd));
         pose proof (ws' := typing_wf_sort wfΣ (unlift_TypUniv hjd')).
    all: assert (ct' : cumulSpec0 typing Σ d' Conv t' t (tSort s'))
      by (eapply cumul_sort_move; [exact ws|exact ws'|exact eqs|exact hwΔ'|];
          apply (context_conversion_cumulSpec0 ihh hwΔ'); now apply cumul_Sym).
    all: assert (tt : typing Σ d' t (tSort s'))
      by (eapply typing_sort_move; [exact ws|exact ws'|exact eqs|exact hwΔ'|];
          apply (context_conversion_typing ihh hwΔ'); exact (unlift_TypUniv hjd)).
    + eapply all_decls_alpha_vass; [now symmetry|now symmetry|exact (ct', tt)].
    + assert (cb' : cumulSpec0 typing Σ d' Conv b' b t').
      { apply (context_conversion_cumulSpec0 ihh hwΔ').
        eapply cumul_Cumul; [now apply cumul_Sym|exact tt'|].
        eapply cumulSpec0_change_pb; exact ct. }
      assert (tb : typing Σ d' b t').
      { apply (context_conversion_typing ihh hwΔ').
        eapply type_Conv; [exact (unlift_TermTyp hjd)|exact tt'|].
        eapply cumulSpec0_change_pb; exact ct. }
      eapply all_decls_alpha_vdef;
        [now symmetry|now symmetry|exact (cb', tb)|exact (ct', tt)].
Qed.

(** Transitivity of context conversion.  The middle context records one sort
    per declaration, which both comparisons are indexed by, so the two agree
    without argument; what needs care is that the second comparison lives in
    the middle prefix and has to be carried to the first one. *)
Lemma conv_ctx_trans {Γ Γ' Γ''} :
  wf_local Σ Γ -> wf_local Σ Γ' ->
  conv_ctx Σ Γ Γ' -> conv_ctx Σ Γ' Γ'' -> conv_ctx Σ Γ Γ''.
Proof using wfΣ gc gcc positivity_stable.
  intros hw hw' h. induction h as [|Δ Δ' d d' h ih hd] in Γ'', hw, hw' |- *.
  - intro h2. depelim h2. constructor.
  - intro h2. depelim h2.
    apply All_local_env_tip in hw as [hwΔ hjd].
    apply All_local_env_tip in hw' as [hwΔ' hjd'].
    pose proof (ihh := ih _ hwΔ hwΔ' h2).
    constructor; [exact ihh|].
    destruct hd as [na na' t t' s s' eqna1 eqs1 [ct tt']
                   |na na' b t b' t' s s' eqna1 eqs1 [cb tb'] [ct tt']];
      depelim c; cbn in hjd, hjd' |- *.
    (* The second comparison is stated at the MIDDLE declaration's sort, so
       carrying it to the first prefix also means carrying it to [s]. *)
    all: pose proof (cl := wf_local_closed_context hwΔ);
         pose proof (ht := unlift_TypUniv hjd);
         pose proof (ws := typing_wf_sort wfΣ ht);
         pose proof (ws' := typing_wf_sort wfΣ (unlift_TypUniv hjd')).
    + eapply all_decls_alpha_vass;
        [now etransitivity|eapply compare_sort_Conv_trans; eassumption|split];
        [eapply cumul_Trans;
           [exact cl|exact ct|
            eapply cumul_sort_move;
              [exact ws'|exact ws|now apply compare_sort_Conv_sym|exact hwΔ|
               exact (context_conversion_cumulSpec0 h hwΔ eqt.1)]]
        |eapply typing_sort_move;
           [exact ws'|exact ws|now apply compare_sort_Conv_sym|exact hwΔ|
            exact (context_conversion_typing h hwΔ eqt.2)]].
    + eapply all_decls_alpha_vdef;
        [now etransitivity|eapply compare_sort_Conv_trans; eassumption| |].
      * split.
        -- eapply cumul_Trans; [exact cl|exact cb|].
           eapply cumul_Cumul;
             [exact (context_conversion_cumulSpec0 h hwΔ eqb.1)|exact ht|
              now apply cumul_Sym].
        -- eapply type_Conv;
             [exact (context_conversion_typing h hwΔ eqb.2)|exact ht|
              now apply cumul_Sym].
      * split;
          [eapply cumul_Trans;
             [exact cl|exact ct|
              eapply cumul_sort_move;
                [exact ws'|exact ws|now apply compare_sort_Conv_sym|exact hwΔ|
                 exact (context_conversion_cumulSpec0 h hwΔ eqt.1)]]
          |eapply typing_sort_move;
             [exact ws'|exact ws|now apply compare_sort_Conv_sym|exact hwΔ|
              exact (context_conversion_typing h hwΔ eqt.2)]].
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
Proof using wfΣ gc gcc positivity_stable.
  intros h w wΞ.
  eapply All_local_env_app_inv in wΞ as [_ wΞ].
  induction Ξ as [|d Ξ ih] in wΞ |- *.
  - split; [exact w|exact h].
  - apply All_local_rel_tip in wΞ as [wΞ hj].
    destruct (ih wΞ) as [w' h'].
    assert (hj' : lift_typing0 (typing Σ (Γ' ,,, Ξ))
                    (j_decl_s d (Some d.(decl_sort)))).
    { eapply lift_typing_impl; [exact hj|].
      intros t T ht. exact (context_cumulativity_typing h' w' ht). }
    exact (cc_snoc_all h' w' hj').
Qed.

(** Lift context-instance transports to conjoined derivations. *)

Lemma ctx_inst_cumul_ctx {Γ Γ' args Ξ} :
  ctx_inst (typing Σ) Γ args Ξ ->
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  ctx_inst (typing Σ) Γ' args Ξ.
Proof using wfΣ gc gcc positivity_stable.
  intros X h w.
  induction X as [|na s t i inst Ξ' Hty X ih|na s b t inst Ξ' X ih]; constructor.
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
Proof using wfΣ gc gcc positivity_stable.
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
Proof using wfΣ gc gcc positivity_stable.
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

End AbstractPositivity.

Set Equations With UIP.
Set Default Goal Selector "!".

Abbreviation cumul_ctx Σ Γ' Γ := (cumul_ctx_pb Cumul Σ Γ' Γ).
Abbreviation conv_ctx Σ Γ' Γ := (cumul_ctx_pb Conv Σ Γ' Γ).
