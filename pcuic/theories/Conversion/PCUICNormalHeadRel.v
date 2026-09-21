(* Distributed under the terms of the MIT license. *)
(** Presentation of a weak-head normal closure.

   If the left term of a related pair is weak-head normal, at a rigid type,
   the right term reduces to a weak-head normal form with the same head: an
   equal sort, a product with related domain and codomain, or a neutral
   spine with related arguments ([COMPLETENESS_PLAN.md], section 3.2). This
   is the second instance of the closure analysis of
   [PCUICNormalSimTerm.v]; the deep lemma consumes it rule by rule. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec
  PCUICInstTyp PCUICConvStatements PCUICCumulTypingCore PCUICTypeJoin PCUICOnFreeVars PCUICCases.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalFormEquality PCUICNormalReduction PCUICNormalDet PCUICNormalSound
  PCUICNormalRename PCUICNormalInjectivity PCUICNormalComplete PCUICAlgoConvSound
  PCUICNormalTransport PCUICNormalInst PCUICNormalClosure
  PCUICNormalSource PCUICNormalEta PCUICNormalSim PCUICNormalSimTyping
  PCUICNormalSimTerm.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

(** The normal forms of neutrals. *)
Definition neutral_nf (n : normal_form) : bool :=
  match n with
  | nfRel _ | nfConst _ _ | nfApp _ _ _ _ | nfCase _ _ _ _ _ _ _ _ _ _ | nfProj _ _ _
  | nfFix _ _ _ => true
  | _ => false
  end.

Section NeutralShape.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma neutral_nf_shape {j} (h : normal_derivation Σ j) :
  forall Γ t n A s, j = nj_neutral Γ t n A s -> neutral_nf n = true.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: first [reflexivity|eauto].
Qed.

End NeutralShape.

Section Present.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).

(** Inductive types and their normal forms. *)
Lemma deep_type_ind_inv {Γ i u args n s} :
  deep_type Σ Γ (mkApps (tInd i u) args) n s -> ∑ ns, n = nfInd i (normal_instance u) ns.
Proof using wfΣ.
  intro h. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ _ ?t), v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) (dn_whnf_ind Σ Γ i u args)) as ee;
    subst t end.
  match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  - match goal with e : mkApps (tInd _ _) _ = mkApps (tInd i u) args |- _ =>
      apply (f_equal head) in e; rw !head_mkApps in e; cbn in e; injection e as -> -> end.
    now eexists.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ (mkApps (tInd _ _) _) _ _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as ee;
      rw head_mkApps in ee; discriminate ee end.
Qed.

Lemma type_whnf_nfInd_inv {Γ A i nu ns s} :
  normal_derivation Σ (nj_type_whnf Γ A (nfInd i nu ns) s) -> ∑ u args, A = mkApps (tInd i u) args.
Proof using Type.
  intro h. inversion h; subst.
  - now eexists _, _.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ _ (nfInd _ _ _) _ _) |- _ =>
      pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end.
Qed.

(** The right derivation of a sort. *)
Lemma deep_type_sort_inv {Γ s n S} :
  deep_type Σ Γ (tSort s) n S -> (n = nfSort s) × (normal_sort_eqb Σ S (Sort.super s) = true).
Proof using wfΣ.
  intro h. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ (tSort s) ?t) |- _ =>
    pose proof (whred_tSort r) as ee; subst t end.
  match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  - split; [reflexivity|assumption].
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ (tSort _) _ _ _) |- _ =>
      exact (deep_whne_not_sort _ _ _ (normal_derivation_neutral_whne H)) end.
Qed.

(** A sort is not a function. *)
Lemma sort_not_function {Γ s na A B} : typing Σ Γ (tSort s) (tProd na A B) -> False.
Proof using wfΣ norm hInj gaps htel.
  intro h.
  destruct (product_type_unique hInj gaps htel h (sort_typing_canon h) whred_refl)
    as (na' & D' & C' & r & _).
  pose proof (whred_tSort r) as e. discriminate e.
Qed.

(** The right source of a sort reduces to a sort, equal for the comparator. *)
Lemma related_sort {Ξ Ξ' s g'} :
  nf_related Σ Ξ Ξ' (tSort s) g' ->
  ∑ s', whred Σ Ξ' g' (tSort s') × (normal_sort_eqb Σ s s' = true).
Proof using wfΣ norm hInj gaps htel.
  intros [A A' n n' nA nA' srt srt' p p' h h' e eA|n n' srt srt' h h' e].
  - assert (en : n = nfSort s).
    { unfold deep_normal in h. inversion h; subst; [discriminate p|].
      match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
      match goal with r : normal_derivation _ (nj_red _ (tSort s) ?t) |- _ =>
        pose proof (whred_tSort r) as ee; subst t end.
      match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
      all: try solve [exfalso; solve_discr].
      - reflexivity.
      - exfalso. eapply sort_not_function; eassumption.
      - exfalso. eapply (sort_not_in_inductive hInj gaps htel); eassumption.
      - exfalso.
        match goal with H : normal_derivation _ (nj_neutral _ (tSort _) _ _ _) |- _ =>
          exact (deep_whne_not_sort _ _ _ (normal_derivation_neutral_whne H)) end. }
    subst n. destruct n'; try discriminate e. cbn in e.
    unfold deep_normal in h'. inversion h'; subst.
    match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
    match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
    + eexists. split; eassumption.
    + exfalso.
      match goal with H : normal_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
        pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end.
  - assert (en : n = nfSort s).
    { unfold deep_type in h. inversion h; subst.
      match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
      match goal with r : normal_derivation _ (nj_red _ (tSort s) ?t) |- _ =>
        pose proof (whred_tSort r) as ee; subst t end.
      match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
      all: try solve [exfalso; solve_discr].
      - reflexivity.
      - exfalso.
        match goal with H : normal_derivation _ (nj_neutral _ (tSort _) _ _ _) |- _ =>
          exact (deep_whne_not_sort _ _ _ (normal_derivation_neutral_whne H)) end. }
    subst n. destruct n'; try discriminate e. cbn in e.
    unfold deep_type in h'. inversion h'; subst.
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
    + eexists. split; eassumption.
    + exfalso.
      match goal with H : normal_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
        pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end.
Qed.

(** The right source of a product reduces to a product, with related domain
    and codomain. *)
Lemma related_prod {Ξ Ξ' na A B g'} :
  nf_related Σ Ξ Ξ' (tProd na A B) g' ->
  ∑ na' A' B', whred Σ Ξ' g' (tProd na' A' B') ×
    (na.(binder_relevance) = na'.(binder_relevance)) ×
    nf_related Σ Ξ Ξ' A A' × nf_related Σ (Ξ ,, vass na A) (Ξ' ,, vass na' A') B B'.
Proof using wfΣ norm hInj gaps htel.
  assert (prod_not_function : forall Γ na0 A0 B0 na1 D C,
    typing Σ Γ (tProd na0 A0 B0) (tProd na1 D C) -> False).
  { intros Γ na0 A0 B0 na1 D C hp.
    destruct (inversion_Prod_principal hp) as (s1 & s2 & _ & _ & hps).
    destruct (product_type_unique hInj gaps htel hp hps whred_refl) as (na' & D' & C' & r & _).
    pose proof (whred_tSort r) as e. discriminate e. }
  (* The right side, once the left normal form is known to be a product. *)
  assert (right_term : forall n'1 n'2 G' nG' srt' r0, Sort.is_prop srt' = false ->
    deep_normal Σ Ξ' g' (nfProd r0 n'1 n'2) G' nG' srt' ->
    ∑ na' A' B' s1' s2', whred Σ Ξ' g' (tProd na' A' B') × (r0 = na'.(binder_relevance)) ×
      deep_type Σ Ξ' A' n'1 s1' × deep_type Σ (Ξ' ,, vass na' A') B' n'2 s2').
  { intros n'1 n'2 G' nG' srt' r0 p' h'. unfold deep_normal in h'. inversion h'; subst.
    match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
    match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
    - eexists _, _, _, _, _. split; [eassumption|]. split; [reflexivity|]. split; eassumption.
    - exfalso.
      match goal with H : normal_derivation _ (nj_neutral _ _ (nfProd _ _ _) _ _) |- _ =>
        pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end. }
  assert (right_type : forall n'1 n'2 srt' r0,
    deep_type Σ Ξ' g' (nfProd r0 n'1 n'2) srt' ->
    ∑ na' A' B' s1' s2', whred Σ Ξ' g' (tProd na' A' B') × (r0 = na'.(binder_relevance)) ×
      deep_type Σ Ξ' A' n'1 s1' × deep_type Σ (Ξ' ,, vass na' A') B' n'2 s2').
  { intros n'1 n'2 srt' r0 h'. unfold deep_type in h'. inversion h'; subst.
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
    - eexists _, _, _, _, _. split; [eassumption|]. split; [reflexivity|]. split; eassumption.
    - exfalso.
      match goal with H : normal_derivation _ (nj_neutral _ _ (nfProd _ _ _) _ _) |- _ =>
        pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end. }
  intros [G G' n n' nG nG' srt srt' p p' h h' e eG|n n' srt srt' h h' e].
  - assert (en : ∑ nA nB s1 s2, (n = nfProd na.(binder_relevance) nA nB) ×
      deep_type Σ Ξ A nA s1 × deep_type Σ (Ξ,, vass na A) B nB s2).
    { unfold deep_normal in h. inversion h; subst; [discriminate p|].
      match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
      match goal with r : normal_derivation _ (nj_red _ (tProd na A B) ?t) |- _ =>
        pose proof (whred_tProd r) as ee; subst t end.
      match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
      all: try solve [exfalso; solve_discr].
      - eexists _, _, _, _. split; [reflexivity|split; eassumption].
      - exfalso. eapply prod_not_function; eassumption.
      - exfalso. eapply (prod_not_in_inductive hInj gaps htel); eassumption.
      - exfalso.
        match goal with H : normal_derivation _ (nj_neutral _ (tProd _ _ _) _ _ _) |- _ =>
          exact (deep_whne_not_product _ _ _ _ _ (normal_derivation_neutral_whne H)) end. }
    destruct en as (nA & nB & s1 & s2 & -> & hA & hB).
    destruct n'; try discriminate e. cbn [normal_form_eqb] in e.
    move/andP: e => [/andP [er eA] eB]. apply eqb_eq in er.
    destruct (right_term _ _ _ _ _ _ p' h') as (na' & A' & B' & s1' & s2' & rr & -> & hA' & hB').
    exists na', A', B'. split; [exact rr|]. split; [exact er|].
    split; [exact (nfr_type Σ _ _ _ _ _ _ _ _ hA hA' eA)|exact (nfr_type Σ _ _ _ _ _ _ _ _ hB hB' eB)].
  - assert (en : ∑ nA nB s1 s2, (n = nfProd na.(binder_relevance) nA nB) ×
      deep_type Σ Ξ A nA s1 × deep_type Σ (Ξ,, vass na A) B nB s2).
    { unfold deep_type in h. inversion h; subst.
      match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
      match goal with r : normal_derivation _ (nj_red _ (tProd na A B) ?t) |- _ =>
        pose proof (whred_tProd r) as ee; subst t end.
      match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
      all: try solve [exfalso; solve_discr].
      - eexists _, _, _, _. split; [reflexivity|split; eassumption].
      - exfalso.
        match goal with H : normal_derivation _ (nj_neutral _ (tProd _ _ _) _ _ _) |- _ =>
          exact (deep_whne_not_product _ _ _ _ _ (normal_derivation_neutral_whne H)) end. }
    destruct en as (nA & nB & s1 & s2 & -> & hA & hB).
    destruct n'; try discriminate e. cbn [normal_form_eqb] in e.
    move/andP: e => [/andP [er eA] eB]. apply eqb_eq in er.
    destruct (right_type _ _ _ _ h') as (na' & A' & B' & s1' & s2' & rr & -> & hA' & hB').
    exists na', A', B'. split; [exact rr|]. split; [exact er|].
    split; [exact (nfr_type Σ _ _ _ _ _ _ _ _ hA hA' eA)|exact (nfr_type Σ _ _ _ _ _ _ _ _ hB hB' eB)].
Qed.

End Present.

(** A fixpoint application is a fixpoint application, which is how the
    inversions discard the fixpoint rule at another shape. *)
Lemma isFixApp_mkApps_fix mfix idx args : isFixApp (mkApps (tFix mfix idx) args) = true.
Proof using Type.
  rw /isFixApp PCUICAstUtils.head_mkApps. reflexivity.
Qed.

(** [inversion] cannot see that a fixpoint application is not a match or a
    sort, because [mkApps] is a function; the head predicate settles it. *)
Lemma fix_app_not {mfix idx args t} :
  fix_headed t = false -> mkApps (tFix mfix idx) args = t -> False.
Proof using Type.
  intros hf e. pose proof (h := fix_headed_mkApps (tFix mfix idx) args).
  rw e in h. cbn in h. rw hf in h. discriminate h.
Qed.

Lemma fix_app_not_isfix {mfix idx args t} :
  isFixApp t = false -> mkApps (tFix mfix idx) args = t -> False.
Proof using Type.
  intros hf e. pose proof (hx := isFixApp_mkApps_fix mfix idx args).
  rw e hf in hx. discriminate hx.
Qed.

Ltac discard_fix_isfix :=
  exfalso; solve
    [ match goal with e : mkApps (tFix _ _) _ = _ |- _ =>
        eapply fix_app_not_isfix; [|exact e]; reflexivity end
    | match goal with e : _ = mkApps (tFix _ _) _ |- _ =>
        eapply fix_app_not_isfix; [|exact (eq_sym e)]; reflexivity end ].

Lemma fix_app_not_app {mfix idx args f a} :
  isFixApp f = false -> mkApps (tFix mfix idx) args = tApp f a -> False.
Proof using Type.
  intros hf e. pose proof (hx := isFixApp_mkApps_fix mfix idx args).
  rw e in hx. unfold isFixApp in hx, hf. rw PCUICAstUtils.head_tapp in hx.
  rw hf in hx. discriminate hx.
Qed.

Ltac discard_fix_shape :=
  exfalso; solve
    [ match goal with e : mkApps (tFix _ _) _ = _ |- _ =>
        eapply fix_app_not; [|exact e]; reflexivity end
    | match goal with e : _ = mkApps (tFix _ _) _ |- _ =>
        eapply fix_app_not; [|exact (eq_sym e)]; reflexivity end ].

Section Presentation.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).
Context (hirr : forall Ξ Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> irrel_step_inst (Σ := Σ) Ξ Δ σ).
Context (hpp : ProofProjObligation (Σ := Σ)).
Context {Δ Δ' : context} (w : wf_local Σ Δ) (w' : wf_local Σ Δ').

(** Rigid sources: weak-head normal forms whose former an instantiation
    keeps. Data ([data_src]), and the neutrals whose head is neither a
    variable nor a constant. *)
Variant rigid_src (Ξ : context) (v : term) : Type :=
| rs_data : data_src v -> rigid_src Ξ v
| rs_stuck : whne Σ Ξ v -> atom_head v = false -> rigid_src Ξ v.

(** Neutral spines with related arguments. *)
(** The head is a variable, or a constant without a body, with equal
    instances. The application of a constant carries the relation of the two
    instances of its declared type, from which the related domain and
    codomain are read; so a constant is not the function of a plain
    application. *)
Inductive neutral_rel : term -> term -> Type :=
| nr_rel i : neutral_rel (tRel i) (tRel i)
| nr_const c u u' decl : declared_constant Σ c decl -> decl.(cst_body) = None ->
    normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
    neutral_rel (tConst c u) (tConst c u')
| nr_capp c u u' decl a a' : declared_constant Σ c decl -> decl.(cst_body) = None ->
    normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
    clos_rel Σ Δ Δ' (decl.(cst_type)@[u]) (decl.(cst_type)@[u']) ->
    clos_rel Σ Δ Δ' a a' -> neutral_rel (tApp (tConst c u) a) (tApp (tConst c u') a')
| nr_app f f' a a' : neutral_rel f f' -> (forall c u, f <> tConst c u) ->
    isFixApp f = false ->
    clos_rel Σ Δ Δ' a a' -> neutral_rel (tApp f a) (tApp f' a')
| nr_proj pr c c' : neutral_rel c c' -> neutral_rel (tProj pr c) (tProj pr c')
(* A match stuck on a neutral scrutinee. The components are those of the
   congruence of the relation, and the two scrutinees are neutral. *)
| nr_case ci p p' c c' brs brs' :
    test_context_k (fun k => on_free_vars (closedP k xpredT)) #|p.(pparams)| p.(pcontext) ->
    test_context_k (fun k => on_free_vars (closedP k xpredT)) #|p'.(pparams)| p'.(pcontext) ->
    clos_list Σ Δ Δ' p.(pparams) p'.(pparams) ->
    clos_list Σ Δ Δ' p.(pindices) p'.(pindices) ->
    normal_form_eqb Σ (normal_instance p.(puinst)) (normal_instance p'.(puinst)) = true ->
    All2 (fun d d' => (decl_name d).(binder_relevance) = (decl_name d').(binder_relevance))
      p.(pcontext) p'.(pcontext) ->
    wf_local Σ (Δ ,,, inst_case_predicate_context p) ->
    wf_local Σ (Δ' ,,, inst_case_predicate_context p') ->
    clos_rel Σ (Δ ,,, inst_case_predicate_context p) (Δ' ,,, inst_case_predicate_context p')
      p.(preturn) p'.(preturn) ->
    clos_brs Σ Δ Δ' p p' brs brs' ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    (∑ T, typing Σ Δ c T) -> (∑ T', typing Σ Δ' c' T') ->
    neutral_rel c c' -> neutral_rel (tCase ci p c brs) (tCase ci p' c' brs')
(* A fixpoint stuck on its recursive argument, with its complete application
   spine, which is the shape [dn_neutral_fix] takes; [nr_app] is guarded by
   the same [isFixApp] condition [dn_neutral_app] carries, so the two rules
   never produce the same term, and projections stay with [nr_proj]. The two
   [whne] witnesses are what [neutral_rel_whne] needs: the relation between
   the spines says nothing about the recursive argument. *)
| nr_fix mfix mfix' idx args args' :
    clos_mfix Σ Δ Δ' (fix_context mfix) (fix_context mfix') mfix mfix' ->
    clos_list Σ Δ Δ' args args' ->
    wf_local Σ (Δ ,,, fix_context mfix) -> wf_local Σ (Δ' ,,, fix_context mfix') ->
    whne Σ Δ (mkApps (tFix mfix idx) args) ->
    whne Σ Δ' (mkApps (tFix mfix' idx) args') ->
    (∑ T, typing Σ Δ (mkApps (tFix mfix idx) args) T) ->
    (∑ T', typing Σ Δ' (mkApps (tFix mfix' idx) args') T') ->
    neutral_rel (mkApps (tFix mfix idx) args) (mkApps (tFix mfix' idx) args').

(** The full inversion of the rule for a stuck fixpoint. [nr_app] cannot
    have produced the term either, since its function would be a fixpoint
    application and the guard forbids exactly that. *)
Lemma neutral_rel_fix_full {mfix idx args N'} :
  neutral_rel (mkApps (tFix mfix idx) args) N' ->
  ∑ mfix' args', (N' = mkApps (tFix mfix' idx) args') ×
    clos_mfix Σ Δ Δ' (fix_context mfix) (fix_context mfix') mfix mfix' ×
    clos_list Σ Δ Δ' args args' ×
    wf_local Σ (Δ ,,, fix_context mfix) × wf_local Σ (Δ' ,,, fix_context mfix') ×
    whne Σ Δ (mkApps (tFix mfix idx) args) ×
    whne Σ Δ' (mkApps (tFix mfix' idx) args') ×
    (∑ T, typing Σ Δ (mkApps (tFix mfix idx) args) T) ×
    (∑ T', typing Σ Δ' (mkApps (tFix mfix' idx) args') T').
Proof using Type.
  intro h. inversion h; subst.
  all: try solve [exfalso; solve_discr].
  - (* an application: its function would be a fixpoint application *)
    exfalso. destruct args using rev_ind; [discriminate H|].
    rw mkApps_app in H. cbn in H. injection H as e1 e2.
    rw e1 isFixApp_mkApps_fix in H1. discriminate H1.
  - (* the fixpoint rule itself *)
    match goal with e : mkApps (tFix _ _) _ = mkApps (tFix _ _) _ |- _ =>
      destruct (mkApps_eq_inj e eq_refl eq_refl) as [e1 e2]; noconf e1; noconf e2 end.
    eexists _, _. split; [reflexivity|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; eassumption.
Qed.

(** The head of a related neutral is a variable, a constant, a match, or a
    stuck fixpoint. *)
Lemma neutral_rel_head {N N'} : neutral_rel N N' ->
  ((atom_head N = true) × (atom_head N' = true)) +
  (((case_headed N = true) × (case_headed N' = true)) +
   ((fix_headed N = true) × (fix_headed N' = true))).
Proof using Type.
  induction 1; cbn; try (left; split; reflexivity).
  - exact IHX.
  - exact IHX.
  - right; left; split; reflexivity.
  - right; right. rw !fix_headed_mkApps. split; reflexivity.
Qed.


(** Related neutrals are fixpoint applications together. This is what the
    application rule needs: its guard gives the condition on the left, and
    the right side inherits it. *)
Lemma neutral_rel_isFixApp {N N'} : neutral_rel N N' -> isFixApp N = isFixApp N'.
Proof using Type.
  induction 1; try reflexivity.
  - rw /isFixApp !PCUICAstUtils.head_tapp. exact IHX.
  - rw !isFixApp_mkApps_fix. reflexivity.
Qed.


(** The relation between two neutral matches: the scrutinees are related. *)
Lemma neutral_rel_case_inv {ci p c brs N'} :
  neutral_rel (tCase ci p c brs) N' ->
  ∑ p' c' brs', (N' = tCase ci p' c' brs') × neutral_rel c c' ×
    (forall c1 Y, clos_rel Σ Δ Δ' c1 Y ->
      clos_rel Σ Δ Δ' (tCase ci p c1 brs) (tCase ci p' Y brs')).
Proof using Type.
  intro h. inversion h; subst; [|discard_fix_shape].
  eexists _, _, _. split; [reflexivity|]. split; [eassumption|].
  intros c1 Y hy. now apply cr_case.
Qed.

(** The full inversion of the rule for a stuck match: all the components
    the congruence carries, which the deep lemma compares one by one. *)
Lemma neutral_rel_case_full {ci p c brs N'} :
  neutral_rel (tCase ci p c brs) N' ->
  ∑ p' c' brs', (N' = tCase ci p' c' brs') ×
    clos_list Σ Δ Δ' p.(pparams) p'.(pparams) ×
    clos_list Σ Δ Δ' p.(pindices) p'.(pindices) ×
    (normal_form_eqb Σ (normal_instance p.(puinst)) (normal_instance p'.(puinst)) = true) ×
    clos_rel Σ (Δ ,,, inst_case_predicate_context p)
      (Δ' ,,, inst_case_predicate_context p') p.(preturn) p'.(preturn) ×
    clos_brs Σ Δ Δ' p p' brs brs' ×
    (inductive_relevance Σ ci.(ci_ind) = Some Relevant) ×
    neutral_rel c c'.
Proof using Type.
  intro h. inversion h; subst; [|discard_fix_shape].
  eexists _, _, _. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** The same head, with related components. *)
Inductive head_rel : term -> term -> Type :=
| hr_sort s s' : normal_sort_eqb Σ s s' = true -> head_rel (tSort s) (tSort s')
| hr_prod na na' A A' B B' :
    na.(binder_relevance) = na'.(binder_relevance) ->
    clos_rel Σ Δ Δ' A A' -> clos_rel Σ (Δ ,, vass na A) (Δ' ,, vass na' A') B B' ->
    head_rel (tProd na A B) (tProd na' A' B')
| hr_ne N N' : neutral_rel N N' -> head_rel N N'
(* Instances of rigid sources with equal normal forms; the right instance is
   weak-head normal. *)
| hr_inst Ξ Ξ' v v' σ σ' :
    rigid_src Ξ v -> rigid_src Ξ' v' -> nf_related Σ Ξ Ξ' v v' -> #|Ξ| = #|Ξ'| ->
    Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
    whnf Σ Δ' v'.[σ'] -> head_rel v.[σ] v'.[σ'].

(** An instance of a rigid source is not a sort, not a product, and its head
    is not a variable. *)
Lemma atom_head_inst_false {v} σ : atom_head v = false -> atom_head v.[σ] = false.
Proof using Type.
  induction v; cbn; try reflexivity; try discriminate; auto.
Qed.

Lemma rigid_src_inst {Ξ v} σ : rigid_src Ξ v ->
  (atom_head v.[σ] = false) × (forall s, v.[σ] <> tSort s) × (forall na A B, v.[σ] <> tProd na A B).
Proof using Type.
  intros [hd|hne ev].
  - destruct hd; rw inst_mkApps; cbn; (split; [now rw atom_head_mkApps|split; intros; intro e; solve_discr]).
  - split; [exact (atom_head_inst_false σ ev)|].
    split; intros; intro e; destruct v; try discriminate ev; try discriminate e.
    + exact (deep_whne_not_sort _ _ _ hne).
    + exact (deep_whne_not_product _ _ _ _ _ hne).
Qed.

(** Inversions of a presentation by the shape of the left term. *)
Lemma head_rel_sort_inv {s W'} :
  head_rel (tSort s) W' -> ∑ s', (W' = tSort s') × (normal_sort_eqb Σ s s' = true).
Proof using Type.
  intro hh. remember (tSort s) as W eqn:eW. destruct hh as [sa sb es| |N N' hN|Ξ Ξ' v v' σ σ' hv];
    try discriminate eW.
  - noconf eW. now exists sb.
  - subst. inversion hN; discard_fix_shape.
  - exfalso. exact ((rigid_src_inst σ hv).2.1 _ eW).
Qed.

Lemma head_rel_prod_inv {na A B W'} :
  head_rel (tProd na A B) W' ->
  ∑ na' A' B', (W' = tProd na' A' B') × (na.(binder_relevance) = na'.(binder_relevance)) ×
    clos_rel Σ Δ Δ' A A' × clos_rel Σ (Δ ,, vass na A) (Δ' ,, vass na' A') B B'.
Proof using Type.
  intro hh. remember (tProd na A B) as W eqn:eW.
  destruct hh as [|na0 na' A0 A' B0 B' er hcA hcB|N N' hN|Ξ Ξ' v v' σ σ' hv]; try discriminate eW.
  - noconf eW. exists na', A', B'. exact (eq_refl, (er, (hcA, hcB))).
  - subst. inversion hN; discard_fix_shape.
  - exfalso. exact ((rigid_src_inst σ hv).2.2 _ _ _ eW).
Qed.

Lemma head_rel_right_prod {W na D C} :
  head_rel W (tProd na D C) -> ∑ na0 A0 B0, W = tProd na0 A0 B0.
Proof using Type.
  intro hh. remember (tProd na D C) as W' eqn:eW.
  destruct hh as [| |N N' hN|Ξ Ξ' v v' σ σ' hv hv']; try discriminate eW.
  - now eexists _, _, _.
  - subst. inversion hN; discard_fix_shape.
  - exfalso. exact ((rigid_src_inst σ' hv').2.2 _ _ _ eW).
Qed.

Lemma head_rel_atom_inv {W W'} : head_rel W W' -> atom_head W = true -> neutral_rel W W'.
Proof using Type.
  intros hh ei. destruct hh as [| |N N' hN|Ξ Ξ' v v' σ σ' hv]; try discriminate ei; [exact hN|].
  rw (rigid_src_inst σ hv).1 in ei. discriminate ei.
Qed.

Lemma neutral_rel_zip {N N' l l'} :
  neutral_rel N N' -> (forall c u a l0, N = tConst c u -> l <> fApp a :: l0) ->
  isFixApp N = false ->
  All2 (frame_rel (Σ := Σ) Δ Δ') l l' -> neutral_rel (zip N l) (zip N' l').
Proof using Type.
  intros hN hc hf0 hl. revert N N' hN hc hf0.
  induction hl as [|f f' l l' hf hl IH]; intros N N' hN hc hf0; [exact hN|].
  destruct hf as [a a' ha|pr]; cbn.
  - apply IH; [|intros ? ? ? ? e; discriminate e|rw /isFixApp PCUICAstUtils.head_tapp; exact hf0].
    apply nr_app; [exact hN| |exact hf0|exact ha].
    intros c u ->. exact (hc c u a l eq_refl eq_refl).
  - apply IH; [|intros ? ? ? ? e; discriminate e|reflexivity]. now apply nr_proj.
Qed.

Definition present_stmt (T T' : term) : Type :=
  whnf Σ Δ T -> ∑ W', whred Σ Δ' T' W' × head_rel T W'.

(** Only an inductive type is data and a type. *)
Lemma deep_type_data {Ξ v n srt} :
  data_src v -> deep_type Σ Ξ v n srt ->
  ∑ i u args ns, (v = mkApps (tInd i u) args) × (n = nfInd i (normal_instance u) ns).
Proof using wfΣ.
  intros hd h.
  assert (hw : whnf Σ Ξ v) by (destruct hd; [apply dn_whnf_ind|apply dn_whnf_construct|apply dn_whnf_cofix]).
  unfold deep_type in h. destruct hd; inversion h; subst.
  all: match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  all: match goal with r : normal_derivation _ (nj_red _ _ ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) hw) as ee; subst t end.
  all: match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  all: try solve [exfalso;
    match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as ee;
      rw head_mkApps in ee; discriminate ee end].
  all: try solve [exfalso; match goal with e : mkApps _ _ = mkApps _ _ |- _ =>
    apply (f_equal head) in e; rw !head_mkApps in e; discriminate e end].
  match goal with e : mkApps (tInd _ _) _ = mkApps (tInd _ _) _ |- _ =>
    pose proof e as e0; apply (f_equal head) in e0; rw !head_mkApps in e0; cbn in e0;
    injection e0 as -> -> end.
  eexists _, _, _, _. split; reflexivity.
Qed.

(** The presentation of an inductive type: the right source reduces to the
    same inductive, applied, with an equal normal form. *)
Lemma present_data_type {Ξ Ξ' v g' σ σ' l l' n n' srt srt'} :
  data_src v -> deep_type Σ Ξ v n srt -> deep_type Σ Ξ' g' n' srt' ->
  normal_form_eqb Σ n n' = true -> #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
  sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') (zip v.[σ] l) (zip g'.[σ'] l') ->
  present_stmt (zip v.[σ] l) (zip g'.[σ'] l').
Proof using wfΣ norm hInj gaps htel hHead hirr w w'.
  intros hd h h' e el hs hs' hr hl hyp _.
  destruct hl as [|f f' l l' hf hl].
  2:{ exfalso. destruct (rigid_typing hyp.1) as [AT hT].
      pose proof (hti := type_inst w hs (deep_type_typing _ _ _ _ _ h)). cbn in hti.
      destruct hf as [a a' ha|pr].
      - refine (nonprod_not_applied hInj gaps htel hti whred_refl (dn_whnf_sort Σ Δ _) _ hT).
        intros; discriminate.
      - refine (sortlike_not_projected hInj gaps htel hti _ hT). left. now eexists. }
  destruct (deep_type_data hd h) as (i & u & args & ns & -> & ->).
  destruct (type_whnf_red h') as (v' & r' & hv').
  pose proof (deep_type_reduct gaps (whred_typing gaps hHead (deep_type_typing _ _ _ _ _ h') r') r' h')
    as h1'.
  destruct n'; try discriminate e.
  assert (ev : ∑ u' args', v' = mkApps (tInd name u') args').
  { pose proof h1' as h2. unfold deep_type in h2. inversion h2; subst.
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    match goal with r : normal_derivation _ (nj_red _ v' ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
      pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) hv') as ee; subst t end.
    match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ =>
      exact (type_whnf_nfInd_inv H) end. }
  destruct ev as (u' & args' & ->). cbn.
  exists (mkApps (tInd name u') args').[σ']. split; [exact (whred_inst w' hs' (hirr _ _ _ w' hs') r')|].
  apply (hr_inst Ξ Ξ'); [apply rs_data; constructor|apply rs_data; constructor| |exact el|exact hs|exact hs'|exact hr|].
  - exact (nfr_type Σ _ _ _ _ _ _ _ _ h h1' e).
  - rw inst_mkApps. cbn. apply dn_whnf_ind.
Qed.

(** A weak-head normal relevant term whose normal form is one of data is
    data, or a term at a record type (normalized by record eta). *)
Lemma data_nf_right {Ξ v n G nG srt} :
  Sort.is_prop srt = false -> deep_normal Σ Ξ v n G nG srt -> whnf Σ Ξ v -> data_nf n = true ->
  data_src v +
  (∑ p mdecl idecl cdecl pdecl u args, declared_projection Σ p mdecl idecl cdecl pdecl ×
    whred Σ Ξ G (mkApps (tInd p.(proj_ind) u) args)).
Proof using wfΣ.
  intros p h hw hn. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ v ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) hw) as ee; subst t end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try discriminate hn.
  - left. constructor.
  - left. constructor.
  - right. eexists _, _, _, _, _, _, _. split; eassumption.
  - left. constructor.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee end.
    destruct n; discriminate.
Qed.

Lemma data_nf_eqb {n n'} : normal_form_eqb Σ n n' = true -> data_nf n = true -> data_nf n' = true.
Proof using Type. destruct n; try discriminate; destruct n'; try discriminate; reflexivity. Qed.

(** The presentation of relevant data: the right source reduces to data with
    an equal normal form. A right source normalized by record eta would put
    the left term at a record type. *)
Lemma present_data_term {Ξ Ξ' v g' σ σ' l l' n n' G G' nG nG' srt srt'} :
  data_src v -> Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ v n G nG srt -> deep_normal Σ Ξ' g' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  (forall na D C, whred Σ Ξ G (tProd na D C) -> False) ->
  (forall pr l0, l <> fProj pr :: l0) ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
  sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') (zip v.[σ] l) (zip g'.[σ'] l') ->
  present_stmt (zip v.[σ] l) (zip g'.[σ'] l').
Proof using wfΣ norm hInj gaps htel hHead hirr w w'.
  intros hd p p' h h' e eG hnp hnproj el hs hs' hr hl hyp _.
  destruct (data_term_inv hd p h hnp) as [hdn hG].
  pose proof (hti := type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2).
  destruct hl as [|f f' l l' hf hl].
  2:{ exfalso. destruct hf as [a a' ha|pr]; [|exact (hnproj _ _ eq_refl)].
      destruct (rigid_typing hyp.1) as [AT hT].
      destruct hG as [[S rG]|(i & u & args & rG)];
        pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi.
      - cbn in rGi. refine (nonprod_not_applied hInj gaps htel hti rGi (dn_whnf_sort Σ Δ S) _ hT).
        intros; discriminate.
      - rw inst_mkApps in rGi. cbn in rGi.
        refine (nonprod_not_applied hInj gaps htel hti rGi (dn_whnf_ind Σ Δ _ _ _) _ hT).
        intros na D C e0. solve_discr. }
  destruct (term_whnf_red p' h') as (v' & r' & hv').
  pose proof (deep_normal_reduct gaps (whred_typing gaps hHead (deep_normal_typing _ _ _ _ _ _ h').2 r')
    r' h') as h1'.
  destruct (data_nf_right p' h1' hv' (data_nf_eqb e hdn))
    as [hd'|(pr & mdecl & idecl & cdecl & pdecl & u' & args' & hdp & rG')].
  - cbn. exists v'.[σ']. split; [exact (whred_inst w' hs' (hirr _ _ _ w' hs') r')|].
    apply (hr_inst Ξ Ξ'); [now apply rs_data|now apply rs_data| |exact el|exact hs|exact hs'|exact hr|].
    + exact (nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ p p' h h1' e eG).
    + destruct hd'; rw inst_mkApps; cbn;
        [apply dn_whnf_ind|apply dn_whnf_construct|apply dn_whnf_cofix].
  - (* the right type is a record type: so is the left one *)
    exfalso.
    pose proof (bd' := deep_normal_boundary _ _ _ _ _ _ _ h').
    pose proof (deep_type_reduct gaps (whred_typing gaps hHead (deep_type_typing _ _ _ _ _ bd') rG')
      rG' bd') as bd1'.
    destruct (deep_type_ind_inv bd1') as [ns' ->].
    pose proof (bd := deep_normal_boundary _ _ _ _ _ _ _ h).
    destruct hG as [[S rG]|(i & u & args & rG)];
      pose proof (deep_type_reduct gaps (whred_typing gaps hHead (deep_type_typing _ _ _ _ _ bd) rG)
        rG bd) as bd1.
    + destruct (deep_type_sort_inv bd1) as [-> _]. discriminate eG.
    + destruct (deep_type_ind_inv bd1) as [ns ->]. cbn [normal_form_eqb] in eG.
      move/andP: eG => [/andP [ei _] _]. apply eqb_eq in ei. subst i.
      pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. rw inst_mkApps in rGi. cbn in rGi.
      destruct (record_has_projs hdp) as [hi hne]. apply hne.
      exact (rigid_not_record hInj gaps htel hyp.1 hti rGi hi).
Qed.

(** The presentation of an instance of a stuck source whose head is not a
    variable. The statement is true and not yet proved (milestone D): a
    source stuck on a variable follows the presentation of its entry. *)

Definition PresentStuckObligation : Type :=
  forall Ξ Ξ' v g' σ σ' l l', whne Σ Ξ v -> atom_head v = false ->
  nf_related Σ Ξ Ξ' v g' -> #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, spine_prop (Σ := Σ)
    (fun T T' => sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') T T' -> present_stmt T T') Δ Δ' (σ y) (σ' y)) ->
  All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
  sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') (zip v.[σ] l) (zip g'.[σ'] l') ->
  present_stmt (zip v.[σ] l) (zip g'.[σ'] l').

(** The presentation of a match and of a fixpoint that are congruences of
    the relation. True and not yet proved (milestone D): a stuck match is
    presented by the presentation of its scrutinee, through the rule for a
    stuck match of [neutral_rel]. *)
Definition PresentCaseObligation : Type :=
  forall ci p p' c c' brs brs' l l',
    clos_rel Σ Δ Δ' (tCase ci p c brs) (tCase ci p' c' brs') ->
    (forall c1 X, clos_rel Σ Δ Δ' c1 X ->
      clos_rel Σ Δ Δ' (tCase ci p c1 brs) (tCase ci p' X brs')) ->
    spine_prop (Σ := Σ)
      (fun T T' => sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') T T' -> present_stmt T T') Δ Δ' c c' ->
    All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
    sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ')
      (zip (tCase ci p c brs) l) (zip (tCase ci p' c' brs') l') ->
    present_stmt (zip (tCase ci p c brs) l) (zip (tCase ci p' c' brs') l').

Definition PresentFixObligation : Type :=
  forall mfix mfix' idx l l',
    clos_rel Σ Δ Δ' (tFix mfix idx) (tFix mfix' idx) ->
    All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
    sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') (zip (tFix mfix idx) l) (zip (tFix mfix' idx) l') ->
    present_stmt (zip (tFix mfix idx) l) (zip (tFix mfix' idx) l').

Context (hpcase : PresentCaseObligation).
Context (hpfix : PresentFixObligation).
Context (hpstuck : PresentStuckObligation).

(** The conclusion of the presentation. *)
Definition present_concl (T T' : term) : Type := present_stmt T T'.

Theorem present {F F'} : clos_rel Σ Δ Δ' F F' ->
  spine_prop (Σ := Σ)
    (fun T T' => sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') T T' -> present_concl T T') Δ Δ' F F'.
Proof using wfΣ norm hInj gaps htel hHead hirr hpp w w' hpcase hpfix hpstuck.
  apply (analysis hInj gaps htel hHead hirr hpp w w' present_concl).
  - intros T T' T1' r q hw. destruct (q hw) as (W' & r1 & hh).
    exists W'. exact (whred_trans r r1, hh).
  - intros T T1 T' st _ hw. exfalso. exact (deep_whnf_nostep_det hw st).
  - (* canonical sources *)
    intros Ξ Ξ' v g' σ σ' l l' hcan hn el hs hs' hr hl hyp hw.
    destruct hcan as [s|na A B|na A b ->].
    + (* a sort *)
      destruct hl as [|f f' l l' hf hl].
      2:{ exfalso. destruct hyp as [hrig _]. destruct (rigid_typing hrig) as [AT hT]. cbn in hT.
          destruct (typing_zip_head hT) as [A1 hA1]. destruct hf as [a a' ha|pr]; cbn in hA1.
          - destruct (PCUICValueShape.inversion_App hA1) as (na0 & D0 & C0 & hf & _).
            exact (sort_not_fun hInj gaps htel hf).
          - destruct (PCUICIotaTyping.inversion_Proj hA1) as (u0 & md & id & cd & pd & args0 & _ & hc & _).
            exact (sort_not_in_inductive hInj gaps htel hc). }
      destruct (related_sort hInj gaps htel hn) as (s' & r & es).
      exists (tSort s'). split; [exact (whred_inst w' hs' (hirr _ _ _ w' hs') r)|].
      now apply hr_sort.
    + (* a product *)
      destruct hl as [|f f' l l' hf hl].
      2:{ exfalso. destruct hyp as [hrig _]. destruct (rigid_typing hrig) as [AT hT]. cbn in hT.
          destruct (typing_zip_head hT) as [A1 hA1]. destruct hf as [a a' ha|pr]; cbn in hA1.
          - destruct (PCUICValueShape.inversion_App hA1) as (na0 & D0 & C0 & hf & _).
            exact (prod_not_fun hInj gaps htel hf).
          - destruct (PCUICIotaTyping.inversion_Proj hA1) as (u0 & md & id & cd & pd & args0 & _ & hc & _).
            exact (prod_not_in_inductive hInj gaps htel hc). }
      destruct (related_prod hInj gaps htel hn) as (na' & A' & B' & r & er & hnA & hnB).
      pose proof (whred_inst w' hs' (hirr _ _ _ w' hs') r) as rr.
      destruct hyp as [hrig [AT' hT']]. destruct (rigid_typing hrig) as [AT hT].
      cbn in hT, hT', rr |- *.
      pose proof (whred_typing gaps hHead hT' rr) as hT1'.
      destruct (inversion_Prod_principal hT) as (s1 & s2 & _ & hB & _).
      destruct (inversion_Prod_principal hT1') as (s1' & s2' & _ & hB' & _).
      pose proof (wext := typing_wf_local hB). pose proof (wext' := typing_wf_local hB').
      exists (tProd na' A'.[σ'] B'.[up 1 σ']). split; [exact rr|].
      apply hr_prod; [exact er|exact (cr_clos Σ Δ Δ' Ξ Ξ' A A' σ σ' el hnA hs hs' hr)|].
      replace B.[up 1 σ] with B.[⇑ σ] by (apply inst_ext; symmetry; apply up_Up).
      replace B'.[up 1 σ'] with B'.[⇑ σ'] by (apply inst_ext; symmetry; apply up_Up).
      refine (cr_clos Σ _ _ (Ξ ,, vass na A) (Ξ' ,, vass na' A') B B' (⇑ σ) (⇑ σ') _ hnB
        (well_subst_Up wext hs) (well_subst_Up wext' hs') (clos_sub_up wext wext' hr)).
      cbn. now rw el.
    + (* an unapplied abstraction is at a product type *)
      exfalso. depelim hl. cbn in hyp.
      destruct hn as [G G' n n' nG nG' srt srt' p p' h h' e eG|n n' srt srt' h h' e].
      * destruct (lambda_term_prod hInj gaps htel p h) as (na1 & D & C & rG).
        pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. cbn in rGi.
        exact (rigid_not_product hInj gaps htel hyp.1
          (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) rGi).
      * unfold deep_type in h. inversion h; subst.
        match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
        match goal with r : normal_derivation _ (nj_red _ (tLambda na A b) ?t),
          v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
          pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) (dn_whnf_lambda Σ _ na A b)) as ee;
          subst t end.
        match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
        all: try solve [solve_discr].
        match goal with H : normal_derivation _ (nj_neutral _ (tLambda _ _ _) _ _ _) |- _ =>
          exact (deep_whne_tLambda_False (normal_derivation_neutral_whne H)) end.
  - (* relevant data *)
    intros Ξ Ξ' v g' σ σ' l l' n n' G G' nG nG' srt srt' hd p p' h h' e eG hnp hnproj el hs hs' hr hl hyp.
    exact (present_data_term hd p p' h h' e eG hnp hnproj el hs hs' hr hl hyp).
  - (* an inductive type *)
    intros Ξ Ξ' v g' σ σ' l l' n n' srt srt' hd h h' e el hs hs' hr hl hyp.
    exact (present_data_type hd h h' e el hs hs' hr hl hyp).
  - (* a variable of the context heads a neutral spine *)
    intros i l l' hl _ _. exists (zip (tRel i) l'). split; [apply whred_refl|].
    apply hr_ne. apply (neutral_rel_zip (nr_rel i)); [intros; discriminate|reflexivity|exact hl].
  - (* a constant without a body heads a neutral spine *)
    intros c u u' decl l l' hd hb eu hl hyp _.
    exists (zip (tConst c u') l'). split; [apply whred_refl|]. apply hr_ne.
    destruct hl as [|f f' l l' hf hl]; [exact (nr_const c u u' decl hd hb eu)|].
    destruct hf as [a a' ha|pr].
    2:{ cbn. apply (neutral_rel_zip (nr_proj pr _ _ (nr_const c u u' decl hd hb eu)));
          [intros; discriminate|reflexivity|exact hl]. }
    assert (pr : clos_rel Σ Δ Δ' (decl.(cst_type)@[u]) (decl.(cst_type)@[u'])).
    { destruct hyp as [hrig [AT' hT']]. destruct (rigid_typing hrig) as [AT hT]. cbn in hT, hT'.
      destruct (typing_zip_head hT) as [A1 hA1]. destruct (typing_zip_head hT') as [A1' hA1'].
      destruct (PCUICValueShape.inversion_App hA1) as (na0 & D0 & C0 & hc & _).
      destruct (PCUICValueShape.inversion_App hA1') as (na0' & D0' & C0' & hc' & _).
      destruct (inversion_Const_consistent hc) as (d1 & hd1 & cu).
      destruct (inversion_Const_consistent hc') as (d2 & hd2 & cu').
      pose proof (declared_constant_uniq hd hd1) as <-. pose proof (declared_constant_uniq hd hd2) as <-.
      exact (const_type_clos w w' hd cu cu' eu). }
    cbn. apply (neutral_rel_zip (nr_capp c u u' decl a a' hd hb eu pr ha));
      [intros; discriminate|reflexivity|exact hl].
  - exact hpcase.
  - exact hpfix.
  - exact hpstuck.
Qed.

End Presentation.
