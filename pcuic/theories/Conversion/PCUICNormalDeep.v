(* Distributed under the terms of the MIT license. *)
(** The deep closure lemma: related closures have equal normal forms.

   By induction on the left derivation ([COMPLETENESS_PLAN.md], section
   3.2), using the simulation along a reduction and the presentation of
   weak-head normal forms. This file starts with the relation between the
   two contexts. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec
  PCUICInstTyp PCUICConvStatements PCUICCumulTypingCore PCUICTypeJoin PCUICWfUniverses
  PCUICSubstitution PCUICSubslet PCUICWeakeningTyp PCUICUnivSubstitutionTyp
  PCUICValidityProj PCUICProjTypeValid PCUICEquality.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalFormEquality PCUICNormalReduction PCUICNormalDet PCUICNormalSound
  PCUICNormalRename PCUICNormalInjectivity PCUICNormalComplete PCUICAlgoConvSound
  PCUICNormalTransport PCUICNormalInst PCUICNormalClosure PCUICNormalSource
  PCUICNormalEta PCUICNormalUnivDet PCUICNormalRecord PCUICAlgoConvCompleteness PCUICAlgoConvInversion PCUICNormalSim
  PCUICNormalSimTyping PCUICNormalSimTerm PCUICNormalHeadRel PCUICNormalSpine.
From MetaRocq.PCUIC.Conversion Require PCUICFixContext.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Section Contexts.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Related contexts: the same length, local definitions at the same
    positions with related bodies, and related types of variables. *)
Definition ctx_rel (Δ Δ' : context) : Type :=
  (#|Δ| = #|Δ'|) ×
  (forall i b, option_map decl_body (nth_error Δ i) = Some (Some b) ->
    ∑ b', (option_map decl_body (nth_error Δ' i) = Some (Some b')) ×
      clos_rel Σ Δ Δ' (lift0 (S i) b) (lift0 (S i) b')) ×
  (forall i b', option_map decl_body (nth_error Δ' i) = Some (Some b') ->
    ∑ b, option_map decl_body (nth_error Δ i) = Some (Some b)) ×
  (forall i d d', nth_error Δ i = Some d -> nth_error Δ' i = Some d' ->
    clos_rel Σ Δ Δ' (lift0 (S i) d.(decl_type)) (lift0 (S i) d'.(decl_type))).

Lemma lift0_S_shift i t : lift0 (S (S i)) t = (lift0 (S i) t).[↑].
Proof using Type. now sigma. Qed.

(** Extension by related domains. *)
Lemma ctx_rel_ext {Δ Δ' na na' A A'} :
  ctx_rel Δ Δ' -> wf_local Σ (Δ ,, vass na A) -> wf_local Σ (Δ' ,, vass na' A') ->
  clos_rel Σ Δ Δ' A A' -> ctx_rel (Δ ,, vass na A) (Δ' ,, vass na' A').
Proof using wfΣ.
  intros (el & hb & hb' & ht) w w' hA. repeat split.
  - cbn. now rw el.
  - intros [|i] b e; cbn in e; [discriminate e|].
    destruct (hb i b e) as (b' & e' & hc). exists b'. split; [exact e'|].
    rw !lift0_S_shift. exact (clos_rel_shift w w' hc).
  - intros [|i] b' e; cbn in e; [discriminate e|]. exact (hb' i b' e).
  - intros [|i] d d' e e'; cbn in e, e'.
    + noconf e. noconf e'. cbn.
      replace (lift0 1 A) with A.[↑] by now sigma.
      replace (lift0 1 A') with A'.[↑] by now sigma.
      exact (clos_rel_shift w w' hA).
    + rw !lift0_S_shift. exact (clos_rel_shift w w' (ht i d d' e e')).
Qed.

End Contexts.

(** A type that is not a record type: the side condition of
    [dn_normal_neutral]. *)
Definition not_record {cf : checker_flags} (Σ : global_env_ext) (A0 : term) : Type :=
  forall i u args mdecl idecl, A0 = mkApps (tInd i u) args ->
    declared_inductive Σ i mdecl idecl -> idecl.(ind_projs) = [].

(** The open obligations of the simulation and of the presentation, for all
    pairs of contexts. They are true statements, not yet proved: see
    [SimStuckObligation] and [PresentStuckObligation]. *)
Record ClosureObligations {cf : checker_flags} (Σ : global_env_ext) : Type := {
  ob_sim_case : forall Δ Δ', @SimCaseObligation cf Σ Δ Δ';
  ob_sim_fix : forall Δ Δ', @SimFixObligation cf Σ Δ Δ';
  ob_sim_stuck : forall Δ Δ', @SimStuckObligation cf Σ Δ Δ';
  ob_present_case : forall Δ Δ', @PresentCaseObligation cf Σ Δ Δ';
  ob_present_fix : forall Δ Δ', @PresentFixObligation cf Σ Δ Δ';
  ob_present_stuck : forall Δ Δ', @PresentStuckObligation cf Σ Δ Δ' }.

(** * Weak-head agreement up to universes *)

Section UnivLinks.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (gaps : CumulTypingStatement Σ) (htel : ind_telescope_let_free Σ)
  (hCtorLF : ctor_args_let_free Σ).
Local Abbreviation φ := (global_ext_constraints Σ).

(** Two types whose weak-head normal forms, when they have them, are equal
    up to universes. *)
Definition wagree (Γ : context) (X Y : term) : Type :=
  forall W W', whred Σ Γ X W -> whnf Σ Γ W -> whred Σ Γ Y W' -> whnf Σ Γ W' -> ueq φ W W'.

Lemma wagree_of_red {Γ X Y} : whred Σ Γ X Y -> wagree Γ X Y.
Proof using wfΣ.
  intros r W W' rW wW rW' wW'.
  destruct (whred_prefix r rW) as [h|h].
  - rw (deep_whnf_unique_det h wW rW' wW'). apply ueq_refl.
  - pose proof (whred_nostep (fun w => deep_whnf_nostep_det wW) h) as ->.
    rw (deep_whnf_unique_det whred_refl wW rW' wW'). apply ueq_refl.
Qed.

Lemma wagree_red_l {Γ X X1 Y} : whred Σ Γ X X1 -> wagree Γ X Y -> wagree Γ X1 Y.
Proof using Type. intros r h W W' rW wW rW' wW'. exact (h W W' (whred_trans r rW) wW rW' wW'). Qed.

Lemma wagree_red_r {Γ X Y Y1} : whred Σ Γ Y Y1 -> wagree Γ X Y -> wagree Γ X Y1.
Proof using Type. intros r h W W' rW wW rW' wW'. exact (h W W' rW wW (whred_trans r rW') wW'). Qed.

Lemma wagree_sym {Γ X Y} : wagree Γ X Y -> wagree Γ Y X.
Proof using Type. intros h W W' rW wW rW' wW'. exact (ueq_sym φ (h W' W rW' wW' rW wW)). Qed.

(** Types equal up to universes agree. *)
Lemma wagree_of_ueq {Γ X Y s} : typing Σ Γ X (tSort s) -> ueq φ X Y -> wagree Γ X Y.
Proof using wfΣ norm.
  intros hX h W W' rW wW rW' wW'.
  destruct (deep_type_normalization_in Γ X s hX) as [nX D].
  unfold deep_type in D. depelim D.
  match goal with hr : normal_derivation _ (nj_red_type _ _ _ _) |- _ =>
    destruct (normal_derivation_udet _ hr) as [gp un]; depelim hr end.
  match goal with r0 : normal_derivation _ (nj_red _ X ?x), w0 : normal_derivation _ (nj_whnf _ ?x) |- _ =>
    rw (deep_whnf_unique_det rW wW r0 w0) end.
  exact (ured_good gp un (uctx_refl φ Γ) h rW' wW').
Qed.

(** Typed types equal up to universes are convertible: they have normal
    forms that are equal, and the comparison of normal forms is sound. *)
Lemma ueq_conv {Γ X Y s s'} : typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort s') -> ueq φ X Y ->
  typing Σ Γ Y (tSort s) × cumulSpec0 typing Σ Γ Conv X Y (tSort s).
Proof using wfΣ norm gaps htel hCtorLF.
  intros hX hY h.
  destruct (deep_type_normalization_in Γ X s hX) as [nX DX].
  destruct (deep_type_normalization_in Γ Y s' hY) as [nY DY].
  destruct (deep_type_ueq (uctx_refl φ Γ) h DX DY) as [_ es].
  pose proof (hY' := typing_retype_sort_eqb (typing_wf_sort wfΣ hX) es hY).
  destruct (deep_type_normalization_in Γ Y s hY') as [nY' DY'].
  destruct (deep_type_ueq (uctx_refl φ Γ) h DX DY') as [en _].
  split; [exact hY'|].
  exact (deep_type_comparison_sound gaps htel hCtorLF
    (deep_ctor_param_telescope (ind_params_let_free_of_telescope htel))
    (deep_record_proj_telescope htel hCtorLF) Γ X Y nX nY' s DX DY' en).
Qed.

Lemma retype_ueq {Γ t A B s s'} : typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  typing Σ Γ B (tSort s') -> ueq φ A B -> typing Σ Γ t B.
Proof using wfΣ norm gaps htel hCtorLF.
  intros ht hA hB h. destruct (ueq_conv hA hB h) as [hB' c].
  exact (type_Cumul _ _ _ _ _ _ ht hB' c).
Qed.

End UnivLinks.

Section Tools.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).
Context (hirr : forall Ξ Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> irrel_step_inst (Σ := Σ) Ξ Δ σ).
Context (hob : ClosureObligations Σ).
Context (hCtorLF : ctor_args_let_free Σ).
Context {Δ Δ' : context} (w : wf_local Σ Δ) (w' : wf_local Σ Δ') (hctx : ctx_rel (Σ := Σ) Δ Δ').

Local Abbreviation shyp := (sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ')).

(** A reduction of the left closure to a weak-head normal form is matched by
    a reduction of the right one to the same head. *)
Lemma present_red {T T' W} :
  clos_rel Σ Δ Δ' T T' -> shyp T T' -> whred Σ Δ T W -> whnf Σ Δ W ->
  ∑ W', whred Σ Δ' T' W' × head_rel (Σ := Σ) (Δ := Δ) (Δ' := Δ') W W'.
Proof using wfΣ norm hInj gaps htel hHead hirr hob hCtorLF w w' hctx.
  intros hc hyp r hw.
  destruct (sim_red hInj gaps htel hHead hirr (proof_proj hInj gaps htel hCtorLF) w w'
    (ob_sim_case _ hob Δ Δ') (ob_sim_fix _ hob Δ Δ') (ob_sim_stuck _ hob Δ Δ') hctx.2.1 r _ _ eq_refl
    T' hc hyp) as (T1' & r1 & hc1 & hyp1).
  destruct (present hInj gaps htel hHead hirr (proof_proj hInj gaps htel hCtorLF) w w' (ob_present_case _ hob Δ Δ') (ob_present_fix _ hob Δ Δ') (ob_present_stuck _ hob Δ Δ')
    hc1 [] [] All2_nil hyp1 hw) as (W' & r2 & hh).
  exists W'. exact (whred_trans r1 r2, hh).
Qed.

(** What is known of a pair of types. *)
Lemma type_sim_hyp {A A' s s'} :
  typing Σ Δ A (tSort s) -> typing Σ Δ' A' (tSort s') -> shyp A A'.
Proof using wfΣ.
  intros h h'. split; [|now exists (tSort s')].
  destruct (PCUICValidityFull.validity_sort_full h) as [S hS].
  exists (tSort s), (Sort.super s). split; [exact h|]. split; [exact (sort_typing_canon hS)|].
  split; [now destruct s|]. split.
  - intros na D C r. pose proof (whred_tSort r) as e. discriminate e.
  - intros i u args mdecl idecl r _. pose proof (whred_tSort r) as e. solve_discr.
Qed.

(** What is known of a pair of relevant terms, the left one at a type whose
    weak-head normal form is not a product. *)
Lemma term_sim_hyp {T T' A A0 A' s} :
  typing Σ Δ T A -> typing Σ Δ A (tSort s) -> Sort.is_prop s = false ->
  whred Σ Δ A A0 -> whnf Σ Δ A0 -> (forall na D C, A0 <> tProd na D C) ->
  not_record Σ A0 -> typing Σ Δ' T' A' -> shyp T T'.
Proof using wfΣ.
  intros hT hA p r hw hn hnr hT'. split; [|now exists A'].
  exists A, s. split; [exact hT|]. split; [exact hA|]. split; [exact p|]. split.
  - intros na D C r'.
    exact (hn _ _ _ (deep_whnf_unique_det r hw r' (dn_whnf_prod Σ Δ na D C))).
  - intros i u args mdecl idecl r' hd.
    exact (hnr _ _ _ _ _ (deep_whnf_unique_det r hw r' (dn_whnf_ind Σ Δ i u args)) hd).
Qed.

End Tools.

Section Deep.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).
Context (hirr : forall Ξ Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> irrel_step_inst (Σ := Σ) Ξ Δ σ).
Context (hob : ClosureObligations Σ).
Context (hCtorLF : ctor_args_let_free Σ).

Local Abbreviation hrel Δ Δ' := (head_rel (Σ := Σ) (Δ := Δ) (Δ' := Δ')).
Local Abbreviation nrel Δ Δ' := (neutral_rel (Σ := Σ) (Δ := Δ) (Δ' := Δ')).

(** The conclusion for types: equal normal forms, and sorts that are
    propositions together. This is what decides whether a term is normalized
    as a proof. Equality of the sorts is not asked: for an inductive type it
    would compare the instances of a declared sort. *)
Definition same_prop (s s' : sort) : Type := Sort.is_prop s = Sort.is_prop s'.

Definition type_concl (n n' : normal_form) (s s' : sort) : Type :=
  (normal_form_eqb Σ n n' = true) × same_prop s s'.

Lemma same_prop_of_eqb {s s'} : normal_sort_eqb Σ s s' = true -> same_prop s s'.
Proof using Type.
  intro e. unfold same_prop. destruct (Sort.is_prop s) eqn:q.
  - destruct s; try discriminate q. now rw (normal_sort_eqb_prop_l e).
  - destruct (Sort.is_prop s') eqn:q'; [|reflexivity].
    destruct s'; try discriminate q'. rw (normal_sort_eqb_prop_r e) in q. discriminate q.
Qed.

Lemma is_prop_super s : Sort.is_prop (Sort.super s) = false.
Proof using Type. now destruct s. Qed.

Lemma is_prop_sort_of_product s1 s2 :
  Sort.is_prop (Sort.sort_of_product s1 s2) = Sort.is_prop s2.
Proof using Type. now destruct s1, s2. Qed.

(** The inferred types of related neutrals: the right one is known up to
    weak-head reduction, since [dn_neutral_red] may have reduced it. *)
Definition type_link (Δ Δ' : context) (A A' : term) : Type :=
  ∑ A'' S, clos_rel Σ Δ Δ' A A'' × wagree (Σ := Σ) Δ' A'' A' × typing Σ Δ' A'' (tSort S).

(** What the deep lemma says of the inferred types of related neutrals: they
    are linked. *)
Definition neutral_info (Δ Δ' : context) (N A A' : term) : Type :=
  type_link Δ Δ' A A'.

(** The motive for weak-head normal terms, with the conversion of the type
    to its weak-head normal form, which the eta rule needs. *)
Definition K_whnf_prop (Γ : context) (W : term) (n : normal_form) (A0 : term)
    (nA : normal_form) (s : sort) : Type :=
  forall Δ' T T' A A' n' nA' s',
    wf_local Σ Γ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Γ Δ' ->
    clos_rel Σ Γ Δ' T T' -> whred Σ Γ T W -> whnf Σ Γ W -> typing Σ Γ T A ->
    typing Σ Γ A (tSort s) -> whred Σ Γ A A0 -> whnf Σ Γ A0 ->
    cumulSpec0 typing Σ Γ Conv A A0 (tSort s) ->
    clos_rel Σ Γ Δ' A A' -> Sort.is_prop s = false ->
    deep_normal Σ Δ' T' n' A' nA' s' ->
    (normal_form_eqb Σ n n' = true) × (normal_form_eqb Σ nA nA' = true).

(** Two arguments at related domains: related closures, or reducts of
    related closures typed at the domains. The second form is what the
    eta-expansion of records needs: its fields are projections of weak-head
    normal forms, whose unreduced forms only are related. *)
Variant arg_rel (Δ Δ' : context) (A A' a a' : term) : Type :=
| ar_clos : clos_rel Σ Δ Δ' a a' -> arg_rel Δ Δ' A A' a a'
| ar_red a0 a0' : whred Σ Δ a0 a -> whred Σ Δ' a0' a' -> clos_rel Σ Δ Δ' a0 a0' ->
    typing Σ Δ a0 A -> typing Σ Δ' a0' A' -> arg_rel Δ Δ' A A' a a'.

(** Related telescopes along related arguments: at each argument the two
    types reduce to products with related domains and codomains, and the
    tails are the codomains instantiated with the arguments. The tails are
    only asked to be related once the arguments are known to be related
    closures, which the deep lemma establishes from their normal forms. For
    the spine of data this is read off the two source derivations, component
    by component, so that no comparison of universe instances of a declared
    type is needed. *)
Inductive tele_rel (Δ Δ' : context) : term -> term -> list term -> list term -> Type :=
| tr_nil T T' : tele_rel Δ Δ' T T' [] []
| tr_cons T T' na na' A A' B B' a a' l l' :
    whred Σ Δ T (tProd na A B) -> whred Σ Δ' T' (tProd na' A' B') ->
    na.(binder_relevance) = na'.(binder_relevance) ->
    clos_rel Σ Δ Δ' A A' -> clos_rel Σ (Δ ,, vass na A) (Δ' ,, vass na' A') B B' ->
    arg_rel Δ Δ' A A' a a' ->
    (clos_rel Σ Δ Δ' a a' -> tele_rel Δ Δ' (B {0 := a}) (B' {0 := a'}) l l') ->
    tele_rel Δ Δ' T T' (a :: l) (a' :: l').

(** Related local contexts: the same shape, with related types and bodies
    in the extended contexts. The normal form of a context is read off these
    component by component. *)
Inductive ctxs_rel (Δ Δ' : context) : context -> context -> Type :=
| csr_nil : ctxs_rel Δ Δ' [] []
| csr_assum Ξ Ξ' (na na' : aname) A A' :
    ctxs_rel Δ Δ' Ξ Ξ' -> na.(binder_relevance) = na'.(binder_relevance) ->
    clos_rel Σ (Δ ,,, Ξ) (Δ' ,,, Ξ') A A' ->
    ctxs_rel Δ Δ' (vass na A :: Ξ) (vass na' A' :: Ξ').

(** Only contexts of assumptions are related: the contexts the match rules
    normalize are let-free, by [ind_telescope_let_free] and
    [ctor_args_let_free]. *)

(** Related branches: the same constructors, with related contexts, types
    and bodies. The two predicates may differ, so the contexts and the types
    the rule computes from them are related rather than equal. *)
Inductive branches_rel (Δ Δ' : context) (ci : case_info) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) (p p' : predicate term)
    : nat -> list constructor_body -> list (branch term) -> list (branch term) -> Type :=
| brr_nil k : branches_rel Δ Δ' ci mdecl idecl p p' k [] [] []
| brr_cons k cdecl ctors br br' brs brs' :
    ctxs_rel Δ Δ'
      (case_branch_type ci.(ci_ind) mdecl idecl p br (case_predicate_term ci mdecl idecl p) k cdecl).1
      (case_branch_type ci.(ci_ind) mdecl idecl p' br' (case_predicate_term ci mdecl idecl p') k cdecl).1 ->
    clos_rel Σ
      (Δ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br (case_predicate_term ci mdecl idecl p) k cdecl).1)
      (Δ' ,,, (case_branch_type ci.(ci_ind) mdecl idecl p' br' (case_predicate_term ci mdecl idecl p') k cdecl).1)
      (case_branch_type ci.(ci_ind) mdecl idecl p br (case_predicate_term ci mdecl idecl p) k cdecl).2
      (case_branch_type ci.(ci_ind) mdecl idecl p' br' (case_predicate_term ci mdecl idecl p') k cdecl).2 ->
    clos_rel Σ
      (Δ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br (case_predicate_term ci mdecl idecl p) k cdecl).1)
      (Δ' ,,, (case_branch_type ci.(ci_ind) mdecl idecl p' br' (case_predicate_term ci mdecl idecl p') k cdecl).1)
      br.(bbody) br'.(bbody) ->
    branches_rel Δ Δ' ci mdecl idecl p p' (S k) ctors brs brs' ->
    branches_rel Δ Δ' ci mdecl idecl p p' k (cdecl :: ctors) (br :: brs) (br' :: brs').

(** Related mutual fixpoints: the same relevances and recursive arguments,
    related types, and related bodies in the extended contexts. *)
Definition mfix_rel (Δ Δ' Ξ Ξ' : context) (ds ds' : mfixpoint term) : Type :=
  All2 (fun d d' => (d.(dname).(binder_relevance) = d'.(dname).(binder_relevance)) ×
    (d.(rarg) = d'.(rarg)) × clos_rel Σ Δ Δ' d.(dtype) d'.(dtype) ×
    clos_rel Σ (Δ ,,, Ξ) (Δ' ,,, Ξ') d.(dbody) d'.(dbody)) ds ds'.

(** The motive of the deep lemma. The subject of a type or term derivation
    is a reduct of the left term of the closure. *)
Definition K_prop (j : normalization_judgment) : Type :=
  match j with
  | nj_type Δ T0 n s => forall Δ' T T' n' s',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      clos_rel Σ Δ Δ' T T' -> whred Σ Δ T T0 -> typing Σ Δ T (tSort s) ->
      deep_type Σ Δ' T' n' s' -> type_concl n n' s s'
  | nj_type_whnf Δ W n s => forall Δ' W' n' s',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      hrel Δ Δ' W W' -> deep_type Σ Δ' W' n' s' -> type_concl n n' s s'
  | nj_normal Δ T0 n A nA s => forall Δ' T T' A' n' nA' s',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      clos_rel Σ Δ Δ' T T' -> whred Σ Δ T T0 -> typing Σ Δ T A ->
      clos_rel Σ Δ Δ' A A' -> deep_normal Σ Δ' T' n' A' nA' s' ->
      (normal_form_eqb Σ n n' = true) × (normal_form_eqb Σ nA nA' = true)
  | nj_normal_whnf Δ W n A0 nA s => K_whnf_prop Δ W n A0 nA s
  | nj_neutral Δ N n A s => forall Δ' N' n' A' s',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      nrel Δ Δ' N N' -> normal_derivation Σ (nj_neutral Δ' N' n' A' s') ->
      (normal_form_eqb Σ n n' = true) × neutral_info Δ Δ' N A A'
  | nj_spine Δ T args ns Tres => forall Δ' T0 T' args' ns' Tres',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      tele_rel Δ Δ' T0 T' args args' -> whred Σ Δ T0 T ->
      normal_derivation Σ (nj_spine Δ' T' args' ns' Tres') -> normal_form_eqb Σ ns ns' = true
  | nj_context Δ Ξ nΞ => forall Δ' Ξ' nΞ',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      wf_local Σ (Δ ,,, Ξ) -> wf_local Σ (Δ' ,,, Ξ') ->
      ctxs_rel Δ Δ' Ξ Ξ' -> normal_derivation Σ (nj_context Δ' Ξ' nΞ') ->
      normal_form_eqb Σ nΞ nΞ' = true
  | nj_branches Δ ci mdecl idecl p k ctors brs nbs => forall Δ' p' brs' nbs',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      branches_rel Δ Δ' ci mdecl idecl p p' k ctors brs brs' ->
      normal_derivation Σ (nj_branches Δ' ci mdecl idecl p' k ctors brs' nbs') ->
      normal_form_eqb Σ nbs nbs' = true
  | nj_mfix Δ Ξ ds nds => forall Δ' Ξ' ds' nds',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      wf_local Σ (Δ ,,, Ξ) -> wf_local Σ (Δ' ,,, Ξ') -> ctx_rel (Σ := Σ) (Δ ,,, Ξ) (Δ' ,,, Ξ') ->
      mfix_rel Δ Δ' Ξ Ξ' ds ds' -> normal_derivation Σ (nj_mfix Δ' Ξ' ds' nds') ->
      normal_form_eqb Σ nds nds' = true
  | _ => unit
  end.

(** The rules of the deep lemma that are not proved yet, by the shape of
    their subject: a neutral whose head is neither a variable nor a constant.
    The obligation carries the left derivation, so it is an instance of the
    lemma itself: true, and not yet proved (milestone D). *)
Variant open_subject (Γ : context) : term -> Type :=
| os_stuck W : whne Σ Γ W -> atom_head W = false -> open_subject Γ W.

Variant open_judgment : normalization_judgment -> Type :=
| oj_type Γ W n s : open_subject Γ W -> open_judgment (nj_type_whnf Γ W n s)
| oj_term Γ W n A0 nA s : open_subject Γ W -> open_judgment (nj_normal_whnf Γ W n A0 nA s).

Definition KOpenObligation : Type :=
  forall j, normal_derivation Σ j -> open_judgment j -> K_prop j.

Context (hopen : KOpenObligation).

(** Types: the reduction phase. *)
Lemma K_type_red {Γ A A0 nA s} :
  normal_derivation Σ (nj_red_type Γ A A0 s) -> K_prop (nj_type_whnf Γ A0 nA s) ->
  K_prop (nj_type Γ A nA s).
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros hr IH Δ' T T' n' s' w w' hctx hc rT hT D'.
  inversion hr; subst.
  pose proof (deep_type_typing _ _ _ _ _ D') as hT'.
  match goal with r : normal_derivation _ (nj_red _ A A0), v : normal_derivation _ (nj_whnf _ A0) |- _ =>
    destruct (present_red hInj gaps htel hHead hirr hob hCtorLF w w' hctx hc
      (type_sim_hyp hT hT') (whred_trans rT r) v) as (W' & r' & hh) end.
  exact (IH Δ' W' n' s' w w' hctx hh
    (deep_type_reduct gaps (whred_typing gaps hHead hT' r') r' D')).
Qed.

(** The right derivation of a product. *)
Lemma deep_type_prod_inv {Γ na A B n S} :
  deep_type Σ Γ (tProd na A B) n S ->
  ∑ nA nB s1 s2, (n = nfProd na.(binder_relevance) nA nB) ×
    (normal_sort_eqb Σ S (Sort.sort_of_product s1 s2) = true) ×
    deep_type Σ Γ A nA s1 × deep_type Σ (Γ ,, vass na A) B nB s2.
Proof using wfΣ.
  intro h. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ (tProd na A B) ?t) |- _ =>
    pose proof (whred_tProd r) as ee; subst t end.
  match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  - eexists _, _, _, _. split; [reflexivity|]. split; [eassumption|]. split; eassumption.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ (tProd _ _ _) _ _ _) |- _ =>
      exact (deep_whne_not_product _ _ _ _ _ (normal_derivation_neutral_whne H)) end.
Qed.

(** Types: a sort. *)
Lemma K_type_sort {Γ s S} :
  normal_sort_eqb Σ S (Sort.super s) = true -> K_prop (nj_type_whnf Γ (tSort s) (nfSort s) S).
Proof using wfΣ.
  intros eS Δ' W' n' s' w w' hctx hh D'.
  destruct (head_rel_sort_inv hh) as (s0' & -> & es).
  destruct (deep_type_sort_inv D') as [-> eS']. split; [exact es|].
  unfold same_prop. rw (same_prop_of_eqb eS) (same_prop_of_eqb eS').
  now rw !is_prop_super.
Qed.

(** Types: a product. *)
Lemma K_type_prod {Γ na A B s1 s2 S nA nB} :
  normal_sort_eqb Σ S (Sort.sort_of_product s1 s2) = true ->
  deep_type Σ Γ A nA s1 -> deep_type Σ (Γ ,, vass na A) B nB s2 ->
  K_prop (nj_type Γ A nA s1) -> K_prop (nj_type (Γ ,, vass na A) B nB s2) ->
  K_prop (nj_type_whnf Γ (tProd na A B) (nfProd na.(binder_relevance) nA nB) S).
Proof using wfΣ.
  intros eS hA hB IHA IHB Δ' W' n' s' w w' hctx hh D'.
  destruct (head_rel_prod_inv hh) as (na' & A' & B' & -> & er & hcA & hcB).
  destruct (deep_type_prod_inv D') as (nA' & nB' & s1' & s2' & -> & eS' & hA' & hB').
    destruct (IHA Δ' A A' nA' s1' w w' hctx hcA whred_refl (deep_type_typing _ _ _ _ _ hA) hA')
      as [eA e1].
    pose proof (wext := typing_wf_local (deep_type_typing _ _ _ _ _ hB)).
    pose proof (wext' := typing_wf_local (deep_type_typing _ _ _ _ _ hB')).
    destruct (IHB _ B B' nB' s2' wext wext' (ctx_rel_ext hctx wext wext' hcA) hcB whred_refl
      (deep_type_typing _ _ _ _ _ hB) hB') as [eB e2].
    split.
    + cbn [normal_form_eqb]. rw er eA eB. now rw eqb_refl.
    + unfold same_prop. rw (same_prop_of_eqb eS) (same_prop_of_eqb eS').
      rw !is_prop_sort_of_product. exact e2.
Qed.

(** ** Neutrals *)



(** A neutral on the left is one on the right: the two contexts have their
    local definitions at the same positions. *)
Lemma neutral_rel_whne {Δ Δ' N N'} :
  ctx_rel (Σ := Σ) Δ Δ' -> nrel Δ Δ' N N' -> whne Σ Δ N -> whne Σ Δ' N'.
Proof using Type.
  intros (el & hb & hb' & ht).
  induction 1 as [i|c u u' decl hd hbody eu|c u u' decl a a' hd hbody eu pr ha|f f' a a' hf IH hnc ha
                 |p c c' hc IH];
    intro hne.
  - unfold whne in hne. inversion hne; subst; try solve [solve_discr].
    apply dn_whne_rel.
    match goal with e : option_map decl_body (nth_error Δ i) = Some None |- _ => rename e into e0 end.
    destruct (nth_error Δ i) as [d|] eqn:ed; [|discriminate e0].
    assert (hi : i < #|Δ'|) by (rw -el; apply nth_error_Some; congruence).
    destruct (nth_error Δ' i) as [d'|] eqn:ed'; [|apply nth_error_None in ed'; lia].
    cbn. destruct (decl_body d') as [b'|] eqn:eb'; [|reflexivity].
    exfalso. destruct (hb' i b') as [b eb]; [now rw ed' /= eb'|].
    rw ed in eb. cbn in eb, e0. congruence.
  - exact (dn_whne_const Σ Δ' c u' decl hd hbody).
  - apply dn_whne_app; [exact (dn_whne_const Σ Δ' c u' decl hd hbody)|reflexivity].
  - destruct (neutral_rel_atom hf) as [ei ei'].
    unfold whne in hne. inversion hne; subst.
    + apply dn_whne_app; [now apply IH|exact (atom_head_not_fix ei')].
    + exfalso. match goal with e : mkApps _ _ = tApp _ _ |- _ =>
        apply (f_equal atom_head) in e; rw atom_head_mkApps in e; cbn in e; congruence end.
    + exfalso. match goal with e : mkApps _ _ = tApp _ _ |- _ =>
        apply (f_equal atom_head) in e; rw atom_head_mkApps in e; cbn in e; congruence end.
    + exfalso. match goal with e : mkApps _ _ = tApp _ _ |- _ =>
        apply (f_equal atom_head) in e; rw atom_head_mkApps in e; cbn in e; congruence end.
    + exfalso. match goal with e : mkApps _ _ = tApp _ _ |- _ =>
        apply (f_equal atom_head) in e; rw atom_head_mkApps in e; cbn in e; congruence end.
  - unfold whne in hne. inversion hne; subst; try solve [solve_discr].
    apply dn_whne_proj. apply IH. assumption.
Qed.

(** The right derivation of a variable. *)
Lemma neutral_var_right {j} (h : normal_derivation Σ j) :
  forall Γ i n A s, j = nj_neutral Γ (tRel i) n A s ->
  (n = nfRel i) × ∑ decl U, (nth_error Γ i = Some decl) ×
    whred Σ Γ (lift0 (S i) decl.(decl_type)) A × typing Σ Γ (lift0 (S i) decl.(decl_type)) (tSort U).
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: try solve [solve_discr].
  - split; [reflexivity|]. eexists _, _. split; [eassumption|]. split; [apply whred_refl|eassumption].
  - match goal with IH : forall Γ i n A s, nj_neutral _ _ _ _ _ = _ -> _ |- _ =>
      destruct (IH _ _ _ _ _ eq_refl) as [-> (decl & U & e & r & ht)] end.
    split; [reflexivity|]. exists decl, U. split; [exact e|]. split; [|exact ht].
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    eapply whred_trans; eassumption.
Qed.

Lemma K_neutral_rel {Γ i decl s} :
  nth_error Γ i = Some decl ->
  K_prop (nj_neutral Γ (tRel i) (nfRel i) (lift0 (S i) decl.(decl_type)) s).
Proof using wfΣ.
  intros e Δ' N' n' A' s' w w' hctx hN D'. inversion hN; subst.
  destruct (neutral_var_right D' _ _ _ _ _ eq_refl) as [-> (decl' & U & e' & r & ht)].
  split; [cbn; apply eqb_refl|].
  exists (lift0 (S i) decl'.(decl_type)), U. split; [exact (hctx.2.2.2 i decl decl' e e')|].
  split; [exact (wagree_of_red r)|exact ht].
Qed.

Lemma K_neutral_red {Γ t A A1 s n} :
  normal_derivation Σ (nj_red_type Γ A A1 s) ->
  K_prop (nj_neutral Γ t n A s) -> K_prop (nj_neutral Γ t n A1 s).
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros hr IH Δ' N' n' A' s' w w' hctx hN D'.
  destruct (IH Δ' N' n' A' s' w w' hctx hN D') as [en (A'' & U & hc & hj & ht)].
  split; [exact en|]. inversion hr; subst.
  match goal with r : normal_derivation _ (nj_red _ A A1), hA : typing _ _ A (tSort s) |- _ =>
    destruct (sim_red hInj gaps htel hHead hirr (proof_proj hInj gaps htel hCtorLF) w w'
    (ob_sim_case _ hob Γ Δ') (ob_sim_fix _ hob Γ Δ') (ob_sim_stuck _ hob Γ Δ') hctx.2.1 r _ _ eq_refl
      A'' hc (type_sim_hyp hA ht)) as (Y & r' & hc1 & _) end.
  exists Y, U. split; [exact hc1|]. split; [exact (wagree_red_l r' hj)|].
  exact (whred_typing gaps hHead ht r').
Qed.

(** The identity substitution is typed. *)
Lemma well_subst_ids {Γ} : wf_local Σ Γ -> Σ ;;; Γ ⊢ ids : Γ.
Proof using Type.
  intro wΓ. split.
  - intros x decl hnth. rw subst_ids. exact (type_Rel Σ Γ x decl wΓ hnth).
  - intros x decl hnth bb hbb. left. exists x, decl.
    split; [reflexivity|]. split; [exact hnth|]. rw hbb. cbn. split.
    + f_equal. sigma. reflexivity.
    + sigma. reflexivity.
Qed.

Lemma subst1_inst_ids a B : B {0 := a} = B.[a ⋅ ids].
Proof using Type.
  unfold subst1. rw subst0_inst. apply inst_ext. now rw subst_consn_tip.
Qed.

(** The right derivation of an application whose head is a variable. *)
Lemma neutral_app_right {j} (h : normal_derivation Σ j) :
  forall Γ f a n T s, j = nj_neutral Γ (tApp f a) n T s -> atom_head f = true ->
  ∑ na A B U nf nA nB na_ s1 s2,
    (n = nfApp nf nA nB na_) ×
    normal_derivation Σ (nj_neutral Γ f nf (tProd na A B) U) ×
    deep_type Σ Γ A nA s1 × deep_type Σ (Γ ,, vass na A) B nB s2 ×
    deep_normal Σ Γ a na_ A nA s1 × whred Σ Γ (B {0 := a}) T ×
    normal_derivation Σ (nj_neutral Γ (tApp f a) n (B {0 := a}) s2).
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  - eexists _, _, _, _, _, _, _, _, _, _. split; [reflexivity|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [apply whred_refl|]. eapply dn_neutral_app; eassumption.
  - exfalso. match goal with e : mkApps _ _ = tApp _ _, ei : atom_head _ = true |- _ =>
      apply (f_equal atom_head) in e; rw atom_head_mkApps in e; cbn in e; congruence end.
  - match goal with IH : forall Γ f a n T s, nj_neutral _ _ _ _ _ = _ -> _,
      ei : atom_head _ = true |- _ =>
      destruct (IH _ _ _ _ _ _ eq_refl ei)
        as (na0 & A0 & B0 & U & nf0 & nA0 & nB0 & na_0 & s10 & s20 & -> & hf & hA & hB & ha & r & hd) end.
    exists na0, A0, B0, U, nf0, nA0, nB0, na_0, s10, s20.
    split; [reflexivity|]. split; [exact hf|]. split; [exact hA|]. split; [exact hB|].
    split; [exact ha|]. split; [|exact hd].
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    eapply whred_trans; eassumption.
Qed.

(** A linked product type gives related domains and codomains, up to
    universes on the right. *)
Lemma link_prod {Δ Δ' na A B na' A' B' sP} :
  wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
  typing Σ Δ (tProd na A B) (tSort sP) ->
  type_link Δ Δ' (tProd na A B) (tProd na' A' B') ->
  ∑ na0 A0 B0 S0, (na.(binder_relevance) = na0.(binder_relevance)) × clos_rel Σ Δ Δ' A A0 ×
    clos_rel Σ (Δ ,, vass na A) (Δ' ,, vass na0 A0) B B0 ×
    ueq (global_ext_constraints Σ) A0 A' × ueq (global_ext_constraints Σ) B0 B' ×
    eq_binder_annot na0 na' × typing Σ Δ' (tProd na0 A0 B0) (tSort S0).
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros w w' hctx hP (P'' & U & hc & hag & ht).
  destruct (present_red hInj gaps htel hHead hirr hob hCtorLF w w' hctx hc
    (type_sim_hyp hP ht) whred_refl (dn_whnf_prod Σ Δ na A B)) as (W' & r' & hh).
  destruct (head_rel_prod_inv hh) as (na0 & A0 & B0 & -> & er & hcA & hcB).
  pose proof (hag _ _ r' (dn_whnf_prod Σ Δ' _ _ _) whred_refl (dn_whnf_prod Σ Δ' _ _ _)) as e.
  unfold ueq in e. depelim e.
  exists na0, A0, B0, U. repeat (split; [eassumption|]).
  exact (whred_typing gaps hHead ht r').
Qed.

(** The type of a neutral constant is a reduct of the declared one. *)
Lemma neutral_const_type {j} (h : normal_derivation Σ j) :
  forall Γ c u n T s, j = nj_neutral Γ (tConst c u) n T s ->
  ∑ decl, declared_constant Σ c decl × (n = nfConst c (normal_instance u)) ×
    whred Σ Γ (decl.(cst_type)@[u]) T.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: try solve [solve_discr].
  - eexists. split; [eassumption|]. split; [reflexivity|apply whred_refl].
  - match goal with IH : forall Γ c u n T s, nj_neutral _ _ _ _ _ = _ -> _ |- _ =>
      destruct (IH _ _ _ _ _ _ eq_refl) as (decl & hd & -> & r) end.
    exists decl. split; [exact hd|]. split; [reflexivity|].
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    eapply whred_trans; eassumption.
Qed.

Lemma neutral_rel_app_inv {Δ Δ' f a N'} :
  nrel Δ Δ' (tApp f a) N' ->
  ∑ f' a', (N' = tApp f' a') × clos_rel Σ Δ Δ' a a' ×
    ((nrel Δ Δ' f f' × (forall c u, f <> tConst c u)) +
     (∑ c u u' decl, (f = tConst c u) × (f' = tConst c u') × declared_constant Σ c decl ×
        (decl.(cst_body) = None) ×
        (normal_form_eqb Σ (normal_instance u) (normal_instance u') = true) ×
        clos_rel Σ Δ Δ' (decl.(cst_type)@[u]) (decl.(cst_type)@[u']))).
Proof using Type.
  intro h. inversion h; subst.
  - eexists _, _. split; [reflexivity|]. split; [eassumption|]. right.
    eexists _, _, _, _. repeat split; try reflexivity; eassumption.
  - eexists _, _. split; [reflexivity|]. split; [eassumption|]. left. split; assumption.
Qed.

Lemma K_neutral_const {Γ c u decl s} :
  declared_constant Σ c decl -> typing Σ Γ (tConst c u) decl.(cst_type)@[u] ->
  K_prop (nj_neutral Γ (tConst c u) (nfConst c (normal_instance u)) decl.(cst_type)@[u] s).
Proof using wfΣ norm.
  intros hd ht Δ' N' n' A' s' w w' hctx hN D'. inversion hN; subst.
  destruct (neutral_const_type D' _ _ _ _ _ _ eq_refl) as (decl' & hd' & -> & r').
  pose proof (declared_constant_uniq hd hd') as <-.
  match goal with eu : normal_form_eqb _ (normal_instance u) (normal_instance ?u1) = true |- _ =>
    rename eu into he end.
  destruct (inversion_Const_consistent ht) as (d1 & hd1 & cu).
  destruct (inversion_Const_consistent (deep_neutral_typing _ _ _ _ _ D')) as (d2 & hd2 & cu').
  pose proof (declared_constant_uniq hd hd1) as <-. pose proof (declared_constant_uniq hd hd2) as <-.
  split; [cbn [normal_form_eqb]; rw eqb_refl; cbn; exact he|].
  destruct (declared_constant_type_typing w' hd cu') as [sT hT].
  exists (decl.(cst_type)@[u']), sT. split; [exact (const_type_clos w w' hd cu cu' he)|].
  split; [exact (wagree_of_red r')|exact hT].
Qed.

Lemma K_neutral_app {Γ f a na A B s1 s2 U nf nA nB na_} :
  normal_derivation Σ (nj_neutral Γ f nf (tProd na A B) U) ->
  deep_type Σ Γ A nA s1 -> deep_type Σ (Γ ,, vass na A) B nB s2 ->
  deep_normal Σ Γ a na_ A nA s1 ->
  K_prop (nj_neutral Γ f nf (tProd na A B) U) -> K_prop (nj_type Γ A nA s1) ->
  K_prop (nj_type (Γ ,, vass na A) B nB s2) -> K_prop (nj_normal Γ a na_ A nA s1) ->
  K_prop (nj_neutral Γ (tApp f a) (nfApp nf nA nB na_) (B {0 := a}) s2).
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros hf hA hB ha IHf IHA IHB IHa Δ' N' n' T' s' w w' hctx hN D'.
  destruct (neutral_rel_app_inv hN) as (f' & a' & -> & hca & hcase).
  assert (ei' : atom_head f' = true).
  { destruct hcase as [[hrf _]|(c & u & u' & decl & _ & -> & _)];
      [exact (neutral_rel_atom hrf).2|reflexivity]. }
  destruct (neutral_app_right D' _ _ _ _ _ _ eq_refl ei')
    as (na' & A' & B' & U' & nf' & nA' & nB' & na_' & s1' & s2' & -> & hf' & hA' & hB' & ha' & r & hd).
  (* the functions have equal normal forms, and related domains and codomains, up to universes
     on the right *)
  assert (hfac : ∑ na0 A0 B0 S0, (normal_form_eqb Σ nf nf' = true) × clos_rel Σ Γ Δ' A A0 ×
    clos_rel Σ (Γ ,, vass na A) (Δ' ,, vass na0 A0) B B0 ×
    ueq (global_ext_constraints Σ) A0 A' × ueq (global_ext_constraints Σ) B0 B' ×
    eq_binder_annot na0 na' × typing Σ Δ' (tProd na0 A0 B0) (tSort S0)).
  { destruct hcase as [[hrf hnc]|(c & u & u' & decl & -> & -> & hdc & hb & eu & pr)].
    - destruct (IHf Δ' f' nf' _ U' w w' hctx hrf hf') as [ef hlink].
      destruct (PCUICValidityFull.validity_sort_full (deep_neutral_typing _ _ _ _ _ hf)) as [sP hP].
      destruct (link_prod w w' hctx hP hlink) as (na0 & A0 & B0 & S0 & er & hcA & hcB & hA0 & hB0 & hn0 & hT0).
      exists na0, A0, B0, S0. exact (ef, (hcA, (hcB, (hA0, (hB0, (hn0, hT0)))))).
    - destruct (IHf Δ' (tConst c u') nf' _ U' w w' hctx (nr_const c u u' decl hdc hb eu) hf')
        as [ef _].
      destruct (neutral_const_type hf _ _ _ _ _ _ eq_refl) as (d0 & hd0 & _ & rl).
      destruct (neutral_const_type hf' _ _ _ _ _ _ eq_refl) as (d0' & hd0' & _ & rl').
      pose proof (declared_constant_uniq hdc hd0) as <-.
      pose proof (declared_constant_uniq hdc hd0') as <-.
      destruct (inversion_Const_consistent (deep_neutral_typing _ _ _ _ _ hf)) as (d1 & hd1 & cu).
      destruct (inversion_Const_consistent (deep_neutral_typing _ _ _ _ _ hf')) as (d2 & hd2 & cu').
      pose proof (declared_constant_uniq hdc hd1) as <-. pose proof (declared_constant_uniq hdc hd2) as <-.
      destruct (declared_constant_type_typing w hdc cu) as [sT hT].
      destruct (declared_constant_type_typing w' hdc cu') as [sT' hT'].
      destruct (present_red hInj gaps htel hHead hirr hob hCtorLF w w' hctx pr (type_sim_hyp hT hT') rl
        (dn_whnf_prod Σ Γ _ _ _)) as (W' & r' & hh).
      destruct (head_rel_prod_inv hh) as (na0' & A0' & B0' & -> & er & hcA & hcB).
      pose proof (deep_whnf_unique_det r' (dn_whnf_prod Σ Δ' _ _ _) rl' (dn_whnf_prod Σ Δ' _ _ _)) as e1.
      injection e1 as -> -> ->.
      destruct (PCUICValidityFull.validity_sort_full (deep_neutral_typing _ _ _ _ _ hf')) as [S0 hS0].
      exists na', A', B', S0. repeat (split; [first [eassumption|apply ueq_refl|reflexivity]|]).
      exact hS0. }
  destruct hfac as (na0 & A0 & B0 & S0 & ef & hcA & hcB & hA0 & hB0 & hn0 & hT0).
  destruct (inversion_Prod_principal hT0) as (sa & sb & hA0t & hB0t & _).
  (* the domains *)
  destruct (deep_type_normalization_in Δ' A0 sa hA0t) as [nA0 DA0].
  destruct (IHA Δ' A A0 nA0 sa w w' hctx hcA whred_refl (deep_type_typing _ _ _ _ _ hA) DA0)
    as [eA0 _].
  destruct (deep_type_ueq (uctx_refl _ Δ') hA0 DA0 hA') as [eA1 _].
  pose proof (eA := normal_form_eqb_trans _ _ _ _ eA0 eA1).
  (* the codomains *)
  pose proof (wext := typing_wf_local (deep_type_typing _ _ _ _ _ hB)).
  pose proof (wext0 := typing_wf_local hB0t).
  destruct (deep_type_normalization_in _ B0 sb hB0t) as [nB0 DB0].
  destruct (IHB _ B B0 nB0 sb wext wext0 (ctx_rel_ext hctx wext wext0 hcA) hcB whred_refl
    (deep_type_typing _ _ _ _ _ hB) DB0) as [eB0 _].
  assert (hu1 : uctx (global_ext_constraints Σ) (Δ' ,, vass na0 A0) (Δ' ,, vass na' A'))
    by (constructor; [exact (hn0, (tt, hA0))|apply uctx_refl]).
  destruct (deep_type_ueq hu1 hB0 DB0 hB') as [eB1 _].
  pose proof (eB := normal_form_eqb_trans _ _ _ _ eB0 eB1).
  (* the arguments, the right one retyped at the related domain *)
  pose proof (hta := (deep_normal_typing _ _ _ _ _ _ ha).2).
  pose proof (hta' := (deep_normal_typing _ _ _ _ _ _ ha').2).
  pose proof (hA't := (deep_normal_typing _ _ _ _ _ _ ha').1).
  pose proof (hta0 := retype_ueq gaps htel hCtorLF hta' hA't hA0t (ueq_sym _ hA0)).
  destruct (deep_normalization_in Δ' a' A0 sa hta0 hA0t) as (nA0' & na0' & Da0).
  destruct (IHa Δ' a a' A0 na0' nA0' sa w w' hctx hca whred_refl hta hcA Da0) as [ea0 _].
  destruct (deep_normal_ueq (uctx_refl _ Δ') (ueq_refl _ a') hA0 Da0 ha') as [ea1 _].
  pose proof (ea := normal_form_eqb_trans _ _ _ _ ea0 ea1).
  split.
  - cbn [normal_form_eqb]. now rw ef eA eB ea.
  - pose proof (hsub := substitution0 hB0t hta0). cbn in hsub.
    exists (B0 {0 := a'}), sb. split; [|split; [|exact hsub]].
    + rw !subst1_inst_ids.
      assert (hs : Σ ;;; Γ ⊢ (a ⋅ ids) : (Γ ,, vass na A)).
      { apply (well_subst_cons (well_subst_ids w)). now rw subst_ids. }
      assert (hs' : Σ ;;; Δ' ⊢ (a' ⋅ ids) : (Δ' ,, vass na0 A0)).
      { apply (well_subst_cons (well_subst_ids w')). now rw subst_ids. }
      exact (clos_rel_inst w w' hs hs' (clos_sub_cons hca (clos_sub_ids Σ Γ Δ')) hcB).
    + apply (wagree_red_r r). apply wagree_sym.
      destruct (PCUICValidityFull.validity_sort_full (deep_neutral_typing _ _ _ _ _ hd)) as [sT hT].
      exact (wagree_of_ueq hT (ueq_subst1 _ (ueq_refl _ a') (ueq_sym _ hB0))).
Qed.

(** Linked sorts are equal for the comparator. *)
Lemma link_sort {Δ Δ' s0 s0' sS} :
  wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
  typing Σ Δ (tSort s0) (tSort sS) ->
  type_link Δ Δ' (tSort s0) (tSort s0') -> normal_sort_eqb Σ s0 s0' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros w w' hctx hS (P'' & U & hc & hag & ht).
  destruct (present_red hInj gaps htel hHead hirr hob hCtorLF w w' hctx hc
    (type_sim_hyp hS ht) whred_refl (dn_whnf_sort Σ Δ s0)) as (W' & r' & hh).
  destruct (head_rel_sort_inv hh) as (sb & -> & es).
  pose proof (hag _ _ r' (dn_whnf_sort Σ Δ' _) whred_refl (dn_whnf_sort Σ Δ' _)) as e.
  apply (normal_sort_eqb_trans _ _ _ _ es). exact (normal_sort_eqb_of_ueq e).
Qed.

(** Types: a neutral. *)
Lemma K_type_neutral {Γ A nA s s0 U} :
  typing Σ Γ A (tSort s) -> whne Σ Γ A ->
  normal_derivation Σ (nj_neutral Γ A nA (tSort s0) U) -> normal_sort_eqb Σ s s0 = true ->
  K_prop (nj_neutral Γ A nA (tSort s0) U) -> K_prop (nj_type_whnf Γ A nA s).
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros hA hne hn es IH.
  destruct (atom_head A) eqn:ei0;
    [|exact (hopen _ (dn_type_neutral Σ Γ A nA s s0 U hA hne hn es)
        (oj_type Γ A nA s (os_stuck Γ A hne ei0)))].
  intros Δ' W' n' s' w w' hctx hh D'.
  pose proof (head_rel_atom_inv hh ei0) as hN.
  - pose proof (neutral_rel_whne hctx hN hne) as hne'.
    destruct (neutral_rel_atom hN) as [ei ei'].
    unfold deep_type in D'. inversion D'; subst.
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    match goal with r : normal_derivation _ (nj_red _ W' ?t), v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
      pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) (dn_whnf_ne Σ _ _ hne')) as ee;
      subst t end.
    match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
    all: try solve [exfalso; first [discriminate ei'|rw atom_head_mkApps in ei'; discriminate ei']].
    match goal with hn' : normal_derivation _ (nj_neutral Δ' W' n' (tSort ?s0') ?U'),
      es' : normal_sort_eqb _ s' ?s0' = true |- _ =>
      destruct (IH Δ' W' n' _ U' w w' hctx hN hn') as [en hlink];
      (split; [exact en|]);
      destruct (PCUICValidityFull.validity_sort_full (deep_neutral_typing _ _ _ _ _ hn)) as [sS hS];
      pose proof (link_sort w w' hctx hS hlink) as e0;
      apply same_prop_of_eqb;
      eapply normal_sort_eqb_trans; [exact es|];
      eapply normal_sort_eqb_trans; [exact e0|]; now apply normal_sort_eqb_sym
    end.
Qed.

(** ** Terms *)

Lemma is_prop_eqb {s s'} : same_prop s s' -> Sort.is_prop s = false -> Sort.is_prop s' = false.
Proof using Type. unfold same_prop. now intros <-. Qed.

(** Proofs. *)
Lemma K_normal_irrel {Γ t A nA} :
  deep_type Σ Γ A nA sProp -> K_prop (nj_type Γ A nA sProp) ->
  K_prop (nj_normal Γ t (nfProof nA) A nA sProp).
Proof using Type.
  intros hA IH Δ' T T' A' n' nA' s' w w' hctx hc rT hT hcA D'.
  pose proof (deep_normal_boundary _ _ _ _ _ _ _ D') as bd.
  destruct (IH Δ' A A' nA' s' w w' hctx hcA whred_refl (deep_type_typing _ _ _ _ _ hA) bd)
    as [eA es].
  unfold same_prop in es. cbn in es. destruct s'; try discriminate es.
  pose proof (deep_normal_prop D') as ->. split; [exact eA|exact eA].
Qed.

(** Terms: the reduction phase. *)
Lemma K_normal_red {Γ t A t1 A1 s n nA} :
  normal_derivation Σ (nj_red_type Γ A A1 s) -> normal_derivation Σ (nj_red_term Γ t t1 A1 s) ->
  Sort.is_prop s = false -> K_whnf_prop Γ t1 n A1 nA s -> K_prop (nj_normal Γ t n A nA s).
Proof using wfΣ.
  intros hrT hrt p IH Δ' T T' A' n' nA' s' w w' hctx hc rT hT hcA D'.
  inversion hrT; subst. inversion hrt; subst.
  match goal with rA : normal_derivation _ (nj_red _ A A1), vA : normal_derivation _ (nj_whnf _ A1),
    hA : typing _ _ A (tSort s), cA : cumulSpec0 _ _ _ _ A A1 _,
    rt : normal_derivation _ (nj_red _ t t1), vt : normal_derivation _ (nj_whnf _ t1) |- _ =>
    exact (IH Δ' T T' A A' n' nA' s' w w' hctx hc (whred_trans rT rt) vt hT hA rA vA cA hcA p D')
  end.
Qed.

(** The right side of a presentation is weak-head normal. *)
Lemma head_rel_whnf {Δ Δ' W W'} :
  ctx_rel (Σ := Σ) Δ Δ' -> whnf Σ Δ W -> hrel Δ Δ' W W' -> whnf Σ Δ' W'.
Proof using Type.
  intros hctx hw hh.
  destruct hh as [sa sb es|na na' A A' B B' er hcA hcB|N N' hN|Ξ0 Ξ0' v v' σ σ' hv hv' hn el hs hs' hr hwv].
  4: exact hwv.
  - apply dn_whnf_sort.
  - apply dn_whnf_prod.
  - destruct (neutral_rel_atom hN) as [ei ei'].
    apply dn_whnf_ne. apply (neutral_rel_whne hctx hN).
    unfold whnf in hw. inversion hw; subst; try assumption.
    all: exfalso; first [discriminate ei|rw atom_head_mkApps in ei; discriminate ei].
Qed.

(** At a type that is not a product: the weak-head normal forms of the two
    terms and of the two types have the same heads, and the right
    derivations are moved to them. *)
Lemma whnf_prelude {Γ Δ' T T' W A A0 A' n' nA' s s'} :
  wf_local Σ Γ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Γ Δ' ->
  clos_rel Σ Γ Δ' T T' -> whred Σ Γ T W -> whnf Σ Γ W -> typing Σ Γ T A ->
  typing Σ Γ A (tSort s) -> whred Σ Γ A A0 -> whnf Σ Γ A0 ->
  clos_rel Σ Γ Δ' A A' -> Sort.is_prop s = false ->
  deep_normal Σ Δ' T' n' A' nA' s' ->
  (forall na D C, A0 <> tProd na D C) -> not_record Σ A0 ->
  ∑ W' A0', hrel Γ Δ' W W' × hrel Γ Δ' A0 A0' × whnf Σ Δ' W' × whnf Σ Δ' A0' ×
    whred Σ Δ' A' A0' × deep_normal Σ Δ' W' n' A' nA' s' × deep_type Σ Δ' A0' nA' s'.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros w w' hctx hc rT vW hT hA rA vA hcA p D' hnp hnr.
  destruct (deep_normal_typing _ _ _ _ _ _ D') as [hA' hT'].
  destruct (present_red hInj gaps htel hHead hirr hob hCtorLF w w' hctx hc
    (term_sim_hyp hT hA p rA vA hnp hnr hT') rT vW) as (W' & r' & hh).
  destruct (present_red hInj gaps htel hHead hirr hob hCtorLF w w' hctx hcA
    (type_sim_hyp hA hA') rA vA) as (A0' & rA' & hhA).
  exists W', A0'. split; [exact hh|]. split; [exact hhA|].
  split; [exact (head_rel_whnf hctx vW hh)|]. split; [exact (head_rel_whnf hctx vA hhA)|].
  split; [exact rA'|]. split.
  - exact (deep_normal_reduct gaps (whred_typing gaps hHead hT' r') r' D').
  - exact (deep_type_reduct gaps (whred_typing gaps hHead hA' rA') rA'
      (deep_normal_boundary _ _ _ _ _ _ _ D')).
Qed.

(** Right derivations of weak-head normal terms. *)
Lemma deep_normal_sort_inv {Γ s n A nA srt} :
  deep_normal Σ Γ (tSort s) n A nA srt -> Sort.is_prop srt = false -> n = nfSort s.
Proof using wfΣ norm hInj gaps htel.
  intros h p. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ (tSort s) ?t) |- _ =>
    pose proof (whred_tSort r) as ee; subst t end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  - reflexivity.
  - exfalso. eapply (sort_not_function hInj gaps htel); eassumption.
  - exfalso. eapply (sort_not_in_inductive hInj gaps htel); eassumption.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ (tSort _) _ _ _) |- _ =>
      exact (deep_whne_not_sort _ _ _ (normal_derivation_neutral_whne H)) end.
Qed.

Lemma prod_not_function {Γ na A B na1 D C} :
  typing Σ Γ (tProd na A B) (tProd na1 D C) -> False.
Proof using wfΣ norm hInj gaps htel.
  intro hp. destruct (inversion_Prod_principal hp) as (s1 & s2 & _ & _ & hps).
  destruct (product_type_unique hInj gaps htel hp hps whred_refl) as (na' & D' & C' & r & _).
  pose proof (whred_tSort r) as e. discriminate e.
Qed.

Lemma deep_normal_prod_inv {Γ na A B n G nG srt} :
  deep_normal Σ Γ (tProd na A B) n G nG srt -> Sort.is_prop srt = false ->
  ∑ nA nB s1 s2, (n = nfProd na.(binder_relevance) nA nB) ×
    deep_type Σ Γ A nA s1 × deep_type Σ (Γ ,, vass na A) B nB s2.
Proof using wfΣ norm hInj gaps htel.
  intros h p. unfold deep_normal in h. inversion h; subst; [discriminate p|].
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
      exact (deep_whne_not_product _ _ _ _ _ (normal_derivation_neutral_whne H)) end.
Qed.

(** The right derivation of an applied variable at a type that is not a
    product: it is a neutral one, or the type is a record type. *)
Lemma deep_normal_neutral_inv {Γ W n A A0 nA srt} :
  deep_normal Σ Γ W n A nA srt -> Sort.is_prop srt = false ->
  whne Σ Γ W -> atom_head W = true -> whred Σ Γ A A0 -> whnf Σ Γ A0 ->
  (forall na D C, A0 <> tProd na D C) ->
  (∑ A1 s1, normal_derivation Σ (nj_neutral Γ W n A1 s1)) +
  (∑ p mdecl idecl cdecl pdecl u args, declared_projection Σ p mdecl idecl cdecl pdecl ×
    (A0 = mkApps (tInd p.(proj_ind) u) args)).
Proof using wfΣ.
  intros h p hne ei rA vA hnp. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ W ?t), v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) (dn_whnf_ne Σ _ _ hne)) as ee; subst t end.
  match goal with r : normal_derivation _ (nj_red _ A ?t), v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r v rA vA) as ee; subst t end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; first [discriminate ei|rw atom_head_mkApps in ei; discriminate ei]].
  - exfalso. eapply hnp; reflexivity.
  - right. eexists _, _, _, _, _, _, _. split; [eassumption|reflexivity].
  - left. now eexists _, _.
Qed.

(** Terms: a sort. *)
Lemma K_normal_sort {Γ s S U} :
  K_prop (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
  K_whnf_prop Γ (tSort s) (nfSort s) (tSort S) (nfSort S) U.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros IH Δ' T T' A A' n' nA' s' w w' hctx hc rT vW hT hA rA vA cA hcA p D'.
  destruct (whnf_prelude w w' hctx hc rT vW hT hA rA vA hcA p D')
    as (W' & A0' & hh & hhA & vW' & vA0' & rA' & DW & DA);
    [intros; discriminate|intros ? ? ? ? ? e0 ?; solve_discr|].
  destruct (IH Δ' A0' nA' s' w w' hctx hhA DA) as [eA es].
  pose proof (is_prop_eqb es p) as p'.
  destruct (head_rel_sort_inv hh) as (sb & -> & es0).
  rw (deep_normal_sort_inv DW p'). split; [exact es0|exact eA].
Qed.

(** Terms: a product. *)
Lemma K_normal_prod {Γ na A B s1 s2 S U nA nB} :
  deep_type Σ Γ A nA s1 -> deep_type Σ (Γ ,, vass na A) B nB s2 ->
  K_prop (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
  K_prop (nj_type Γ A nA s1) -> K_prop (nj_type (Γ ,, vass na A) B nB s2) ->
  K_whnf_prop Γ (tProd na A B) (nfProd na.(binder_relevance) nA nB) (tSort S) (nfSort S) U.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros hA hB IH IHA IHB Δ' T T' A_ A_' n' nA' s' w w' hctx hc rT vW hT hA_ rA vA cA hcA p D'.
  destruct (whnf_prelude w w' hctx hc rT vW hT hA_ rA vA hcA p D')
    as (W' & A0' & hh & hhA & vW' & vA0' & rA' & DW & DA);
    [intros; discriminate|intros ? ? ? ? ? e0 ?; solve_discr|].
  destruct (IH Δ' A0' nA' s' w w' hctx hhA DA) as [eA es].
  pose proof (is_prop_eqb es p) as p'.
  destruct (head_rel_prod_inv hh) as (na' & A' & B' & -> & er & hcA0 & hcB0).
  destruct (deep_normal_prod_inv DW p') as (nA0' & nB0' & s1' & s2' & -> & hA' & hB').
  destruct (IHA Δ' A A' nA0' s1' w w' hctx hcA0 whred_refl (deep_type_typing _ _ _ _ _ hA) hA')
    as [eA0 _].
  pose proof (wext := typing_wf_local (deep_type_typing _ _ _ _ _ hB)).
  pose proof (wext' := typing_wf_local (deep_type_typing _ _ _ _ _ hB')).
  destruct (IHB _ B B' nB0' s2' wext wext' (ctx_rel_ext hctx wext wext' hcA0) hcB0 whred_refl
    (deep_type_typing _ _ _ _ _ hB) hB') as [eB0 _].
  split; [|exact eA]. cbn [normal_form_eqb]. rw er eA0 eB0. now rw eqb_refl.
Qed.

(** Terms: a neutral. *)
Lemma K_normal_neutral {Γ t A n nA s A1 s1} :
  (match A with tProd _ _ _ => False | _ => True end) -> not_record Σ A ->
  normal_derivation Σ (nj_normal_whnf Γ t n A nA s) ->
  normal_derivation Σ (nj_type_whnf Γ A nA s) ->
  normal_derivation Σ (nj_neutral Γ t n A1 s1) ->
  K_prop (nj_type_whnf Γ A nA s) -> K_prop (nj_neutral Γ t n A1 s1) ->
  K_whnf_prop Γ t n A nA s.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros hnp hnr hd0 htw hn IH IHn.
  pose proof (normal_derivation_neutral_whne hn) as hne. cbn in hne.
  destruct (atom_head t) eqn:ei0;
    [|exact (hopen _ hd0 (oj_term Γ t n A nA s (os_stuck Γ t hne ei0)))].
  intros Δ' T T' A_ A_' n' nA' s' w w' hctx hc rT vW hT hA_ rA vA cA hcA p D'.
  assert (hnp0 : forall na D C, A <> tProd na D C) by (intros na D C e; subst; exact hnp).
  destruct (whnf_prelude w w' hctx hc rT vW hT hA_ rA vA hcA p D' hnp0 hnr)
    as (W' & A0' & hh & hhA & vW' & vA0' & rA' & DW & DA).
  destruct (IH Δ' A0' nA' s' w w' hctx hhA DA) as [eA es].
  pose proof (is_prop_eqb es p) as p'.
  pose proof (head_rel_atom_inv hh ei0) as hN.
  destruct (neutral_rel_atom hN) as [ei ei'].
  assert (hnp' : forall na D C, A0' <> tProd na D C).
  { intros na D C e. subst. destruct (head_rel_right_prod hhA) as (na0 & A0 & B0 & ->). exact hnp. }
  destruct (deep_normal_neutral_inv DW p' (neutral_rel_whne hctx hN hne) ei' rA' vA0' hnp')
    as [(A1' & s1' & hn')|(pr & md & id & cd & pd & u0 & args0 & hdp & eA0)].
  - destruct (IHn Δ' W' n' A1' s1' w w' hctx hN hn') as [en _].
    split; [exact en|exact eA].
  - (* the right type is a record type: so is the left one, by the normal forms *)
    exfalso. subst A0'. destruct (deep_type_ind_inv DA) as [ns0 ->].
    destruct nA; try discriminate eA. cbn [normal_form_eqb] in eA.
    move/andP: eA => [/andP [ei1 _] _]. apply eqb_eq in ei1. subst.
    destruct (type_whnf_nfInd_inv htw) as (u1 & args1 & ->).
    destruct (record_has_projs hdp) as [hi hne1].
    exact (hne1 (hnr _ _ _ _ _ eq_refl hi)).
Qed.

(** Terms: a function. The body derivation is about the eta-body of the
    weak-head normal form, a reduct of the eta-body of the closure. *)
Lemma K_normal_fun {Γ na f A B s1 s2 S nA nB nf} :
  typing Σ Γ (tProd na A B) (tSort S) ->
  normal_sort_eqb Σ S (Sort.sort_of_product s1 s2) = true ->
  deep_type Σ Γ A nA s1 -> deep_type Σ (Γ ,, vass na A) B nB s2 ->
  K_prop (nj_type Γ A nA s1) -> K_prop (nj_type (Γ ,, vass na A) B nB s2) ->
  K_prop (nj_normal (Γ ,, vass na A) (tApp (lift0 1 f) (tRel 0)) nf B nB s2) ->
  K_whnf_prop Γ f (nfLambda na.(binder_relevance) nA nB nf) (tProd na A B)
    (nfProd na.(binder_relevance) nA nB) S.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros hP eS hA hB IHA IHB IHb Δ' T T' A_ A_' n' nA' s' w w' hctx hc rT vW hT hA_ rA vA cA
    hcA p D'.
  destruct (deep_normal_typing _ _ _ _ _ _ D') as [hA_' hT'].
  destruct (present_red hInj gaps htel hHead hirr hob hCtorLF w w' hctx hcA
    (type_sim_hyp hA_ hA_') rA vA) as (A0' & rA' & hhA).
  destruct (head_rel_prod_inv hhA) as (na' & A' & B' & -> & er & hcA0 & hcB0).
  pose proof (deep_type_reduct gaps (whred_typing gaps hHead hA_' rA') rA'
    (deep_normal_boundary _ _ _ _ _ _ _ D')) as bd.
  destruct (deep_type_prod_inv bd) as (nA0' & nB0' & s1' & s2' & enA' & eS' & hA' & hB').
  destruct (IHA Δ' A A' nA0' s1' w w' hctx hcA0 whred_refl (deep_type_typing _ _ _ _ _ hA) hA')
    as [eA e1].
  pose proof (wext := typing_wf_local (deep_type_typing _ _ _ _ _ hB)).
  pose proof (wext' := typing_wf_local (deep_type_typing _ _ _ _ _ hB')).
  pose proof (hctx' := ctx_rel_ext hctx wext wext' hcA0).
  destruct (IHB _ B B' nB0' s2' wext wext' hctx' hcB0 whred_refl
    (deep_type_typing _ _ _ _ _ hB) hB') as [eB e2].
  assert (es : same_prop S s').
  { unfold same_prop. rw (same_prop_of_eqb eS) (same_prop_of_eqb eS').
    rw !is_prop_sort_of_product. exact e2. }
  pose proof (is_prop_eqb es p) as p'.
  destruct (eta_body gaps D' p' rA') as (nA1 & nB1 & nb & s1'' & s2'' & en' & eG' & hA'' & hB'' & hb').
  subst n'. rw eG' in enA'. injection enA' as -> ->. subst nA'.
  (* the eta-bodies *)
  assert (hcb : clos_rel Σ (Γ ,, vass na A) (Δ' ,, vass na' A')
    (tApp (lift0 1 T) (tRel 0)) (tApp (lift0 1 T') (tRel 0))).
  { apply cr_app; [|apply cr_rel].
    replace (lift0 1 T) with T.[↑] by now sigma.
    replace (lift0 1 T') with T'.[↑] by now sigma.
    exact (clos_rel_shift wext wext' hc). }
  assert (hTP : typing Σ Γ T (tProd na A B)).
  { eapply type_Cumul; [exact hT|exact hP|]. eapply cumulSpec0_change_pb. exact cA. }
  destruct (IHb _ _ _ B' nb nB0' s2'' wext wext' hctx' hcb
    (whred_app (tRel 0) (whred_lift (Ξ := [vass na A]) wext rT))
    (eta_body_typing wext hP hTP) hcB0 hb') as [eb _].
  split; cbn [normal_form_eqb]; rw er eA eB ?eb; now rw eqb_refl.
Qed.

(** ** Spines *)

(** The right derivation of a spine, read through its let and step rules. *)
Lemma spine_nil_right {j} (h : normal_derivation Σ j) :
  forall Γ T ns Tres, j = nj_spine Γ T [] ns Tres -> ns = nfNil.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_spine _ _ _ _ _ |- _ => noconf e end.
  all: eauto.
Qed.

Lemma spine_cons_right {j} (h : normal_derivation Σ j) :
  forall Γ T a args ns Tres, j = nj_spine Γ T (a :: args) ns Tres ->
  ∑ na A B n nA nB s s2 ns0,
    whred Σ Γ T (tProd na A B) ×
    (ns = nfCons (nfArg na.(binder_relevance) nA nB n) ns0) ×
    deep_normal Σ Γ a n A nA s × deep_type Σ (Γ ,, vass na A) B nB s2 ×
    normal_derivation Σ (nj_spine Γ (B {0 := a}) args ns0 Tres).
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_spine _ _ _ _ _ |- _ => noconf e end.
  - eexists _, _, _, _, _, _, _, _, _. split; [apply whred_refl|]. split; [reflexivity|].
    split; [eassumption|]. split; eassumption.
  - match goal with IH : forall Γ T a args ns Tres, nj_spine _ _ _ _ _ = _ -> _ |- _ =>
      destruct (IH _ _ _ _ _ _ eq_refl) as (na0 & A0 & B0 & n0 & nA0 & nB0 & s0 & s20 & ns0 & r & e & rest) end.
    exists na0, A0, B0, n0, nA0, nB0, s0, s20, ns0. split; [|exact (e, rest)].
    exact (whred_trans (whred1_whred (dn_zeta Σ _ _ _ _ _)) r).
  - match goal with IH : forall Γ T a args ns Tres, nj_spine _ _ _ _ _ = _ -> _ |- _ =>
      destruct (IH _ _ _ _ _ _ eq_refl) as (na0 & A0 & B0 & n0 & nA0 & nB0 & s0 & s20 & ns0 & r & e & rest) end.
    exists na0, A0, B0, n0, nA0, nB0, s0, s20, ns0. split; [|exact (e, rest)].
    eapply whred_trans; [eapply whred1_whred; eassumption|exact r].
Qed.

Lemma K_spine_nil {Γ T} : K_prop (nj_spine Γ T [] nfNil T).
Proof using Type.
  intros Δ' T0 T' args' ns' Tres' w w' hctx htele rT D'. inversion htele; subst.
  now rw (spine_nil_right D' _ _ _ _ eq_refl).
Qed.

Lemma K_spine_cons {Γ na A B a args n ns T nA nB s s2} :
  deep_normal Σ Γ a n A nA s -> deep_type Σ (Γ ,, vass na A) B nB s2 ->
  K_prop (nj_normal Γ a n A nA s) -> K_prop (nj_type (Γ ,, vass na A) B nB s2) ->
  K_prop (nj_spine Γ (B {0 := a}) args ns T) ->
  K_prop (nj_spine Γ (tProd na A B) (a :: args)
    (nfCons (nfArg na.(binder_relevance) nA nB n) ns) T).
Proof using wfΣ norm gaps.
  intros ha hB IHa IHB IHr Δ' T0 T' args' ns' Tres' w w' hctx htele rT D'.
  inversion htele as [|T1 T1' na1 na' A1 A' B1 B' a1 a' l1 l' r1 r1' er hcA hcB har htail]; subst.
  pose proof (deep_whnf_unique_det r1 (dn_whnf_prod Σ Γ _ _ _) rT (dn_whnf_prod Σ Γ _ _ _)) as e.
  injection e as -> -> ->.
  destruct (spine_cons_right D' _ _ _ _ _ _ eq_refl)
    as (na0 & A0 & B0 & n0 & nA0 & nB0 & s0 & s20 & ns0 & r0 & -> & ha' & hB' & Dr').
  pose proof (deep_whnf_unique_det r1' (dn_whnf_prod Σ Δ' _ _ _) r0 (dn_whnf_prod Σ Δ' _ _ _)) as e.
  injection e as -> -> ->.
  assert (hna : (normal_form_eqb Σ n n0 = true) × (normal_form_eqb Σ nA nA0 = true)).
  { destruct har as [hca|a0 a0' ra ra' hc0 ht0 ht0'].
    - exact (IHa Δ' a a' A0 n0 nA0 s0 w w' hctx hca whred_refl
        (deep_normal_typing _ _ _ _ _ _ ha).2 hcA ha').
    - exact (IHa Δ' a0 a0' A0 n0 nA0 s0 w w' hctx hc0 ra ht0 hcA
        (deep_normal_expand gaps ht0' ra' ha')). }
  destruct hna as [en eA].
  pose proof (hca := clos_rel_of_normal w w' hctx.1 (well_subst_ids w) (well_subst_ids w')
    (clos_sub_ids Σ Γ Δ') ha ha' en eA).
  rw !subst_ids in hca.
  pose proof (wext := typing_wf_local (deep_type_typing _ _ _ _ _ hB)).
  pose proof (wext' := typing_wf_local (deep_type_typing _ _ _ _ _ hB')).
  destruct (IHB _ B B0 nB0 s20 wext wext' (ctx_rel_ext hctx wext wext' hcA) hcB whred_refl
    (deep_type_typing _ _ _ _ _ hB) hB') as [eB _].
  pose proof (IHr Δ' _ _ l' ns0 Tres' w w' hctx (htail hca) whred_refl Dr') as er0.
  cbn [normal_form_eqb]. rw er eA eB en er0. now rw eqb_refl.
Qed.

Lemma K_spine_let {Γ na b B T args ns T'} :
  K_prop (nj_spine Γ (T {0 := b}) args ns T') -> K_prop (nj_spine Γ (tLetIn na b B T) args ns T').
Proof using Type.
  intros IH Δ' T0 T1 args' ns' Tres' w w' hctx htele rT D'.
  exact (IH Δ' T0 T1 args' ns' Tres' w w' hctx htele
    (whred_trans rT (whred1_whred (dn_zeta Σ Γ na b B T))) D').
Qed.

Lemma K_spine_step {Γ T U args ns T'} :
  whred1 Σ Γ T U -> K_prop (nj_spine Γ U args ns T') -> K_prop (nj_spine Γ T args ns T').
Proof using Type.
  intros st IH Δ' T0 T1 args' ns' Tres' w w' hctx htele rT D'.
  exact (IH Δ' T0 T1 args' ns' Tres' w w' hctx htele
    (whred_trans rT (whred1_whred st)) D').
Qed.

(** Extending a context by the instance of a domain. *)
Lemma wf_local_vass_inst {Δ Ξ σ na A} :
  wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> wf_local Σ (Ξ ,, vass na A) -> wf_local Σ (Δ ,, vass na A.[σ]).
Proof using wfΣ.
  intros w hs wext. destruct (All_local_env_tip wext) as [_ hj].
  destruct hj as (hb & s0 & hA & er). cbn in hA, er.
  constructor; [exact w|]. exact (hb, (s0; (type_inst w hs hA, er))).
Qed.

Lemma tele_rel_expand_l {Δ Δ' T T1 T' l l'} :
  whred Σ Δ T T1 -> tele_rel Δ Δ' T1 T' l l' -> tele_rel Δ Δ' T T' l l'.
Proof using wfΣ.
  intros r h. destruct h; [constructor|].
  eapply tr_cons; try eassumption. eapply whred_trans; eassumption.
Qed.

(** ** Local contexts *)

(** Two contexts related component by component are related as contexts. *)
Lemma ctx_rel_of_ctxs {Γ Δ' Ξ Ξ'} :
  ctx_rel (Σ := Σ) Γ Δ' -> wf_local Σ (Γ ,,, Ξ) -> wf_local Σ (Δ' ,,, Ξ') ->
  ctxs_rel Γ Δ' Ξ Ξ' -> ctx_rel (Σ := Σ) (Γ ,,, Ξ) (Δ' ,,, Ξ').
Proof using wfΣ.
  intros hctx w w' h. induction h as [|Ξ Ξ' na na' A A' h IH er hA].
  - exact hctx.
  - exact (ctx_rel_ext (IH (wf_local_app_l Σ (Γ ,,, Ξ) [vass na A] w)
      (wf_local_app_l Σ (Δ' ,,, Ξ') [vass na' A'] w')) w w' hA).
Qed.

Lemma context_nil_right {Γ Ξ' n} : normal_derivation Σ (nj_context Γ Ξ' n) -> Ξ' = [] -> n = nfNil.
Proof using Type. intros h e. inversion h; subst; [reflexivity|discriminate|discriminate]. Qed.

Lemma context_assum_right {Γ Ξ' na' A' n} :
  normal_derivation Σ (nj_context Γ (vass na' A' :: Ξ') n) ->
  ∑ nA nΞ s, (n = nfCons (nfAssum na'.(binder_relevance) nA) nΞ) ×
    normal_derivation Σ (nj_context Γ Ξ' nΞ) × deep_type Σ (Γ ,,, Ξ') A' nA s.
Proof using Type.
  intro h. inversion h; subst.
  eexists _, _, _. split; [reflexivity|]. split; eassumption.
Qed.

Lemma K_context_nil {Γ} : K_prop (nj_context Γ [] nfNil).
Proof using Type.
  intros Δ' Ξ' nΞ' w w' hctx wx wx' h D'.
  inversion h; subst. rw (context_nil_right D' eq_refl). reflexivity.
Qed.

Lemma K_context_assum {Γ Ξ na A s nΞ nA} :
  deep_type Σ (Γ ,,, Ξ) A nA s ->
  K_prop (nj_context Γ Ξ nΞ) -> K_prop (nj_type (Γ ,,, Ξ) A nA s) ->
  K_prop (nj_context Γ (vass na A :: Ξ) (nfCons (nfAssum na.(binder_relevance) nA) nΞ)).
Proof using wfΣ.
  intros hA IHΞ IHA Δ' Ξ'0 nΞ' w w' hctx wx wx' h D'.
  inversion h as [| Ξ0 Ξ1 na0 na' A0 A' hr er hcA]; subst.
  destruct (context_assum_right D') as (nA' & nΞ'0 & s' & -> & DΞ' & DA').
  pose proof (wp := wf_local_app_l Σ (Γ ,,, Ξ) [vass na A] wx).
  pose proof (wp' := wf_local_app_l Σ (Δ' ,,, Ξ1) [vass na' A'] wx').
  pose proof (eΞ := IHΞ Δ' Ξ1 nΞ'0 w w' hctx wp wp' hr DΞ').
  pose proof (eA := (IHA (Δ' ,,, Ξ1) A A' nA' s' wp wp'
    (ctx_rel_of_ctxs hctx wp wp' hr) hcA whred_refl (deep_type_typing _ _ _ _ _ hA) DA').1).
  cbn [normal_form_eqb]. now rw er eqb_refl eA eΞ.
Qed.

(** ** Branches *)

Lemma branches_nil_right {Γ ci mdecl idecl p' k ctors n} :
  normal_derivation Σ (nj_branches Γ ci mdecl idecl p' k ctors [] n) -> n = nfNil.
Proof using Type. intro h. inversion h; subst; reflexivity. Qed.

Lemma branches_cons_right {Γ ci mdecl idecl p' k cdecl ctors br' brs' n} :
  normal_derivation Σ (nj_branches Γ ci mdecl idecl p' k (cdecl :: ctors) (br' :: brs') n) ->
  ∑ nctx nty nb nbs s,
    (n = nfCons (nfBranch nctx nty nb) nbs) ×
    normal_derivation Σ (nj_context Γ
      (case_branch_type ci.(ci_ind) mdecl idecl p' br' (case_predicate_term ci mdecl idecl p') k cdecl).1
      nctx) ×
    deep_type Σ (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p' br'
      (case_predicate_term ci mdecl idecl p') k cdecl).1)
      (case_branch_type ci.(ci_ind) mdecl idecl p' br'
        (case_predicate_term ci mdecl idecl p') k cdecl).2 nty s ×
    deep_normal Σ (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p' br'
      (case_predicate_term ci mdecl idecl p') k cdecl).1)
      br'.(bbody) nb
      (case_branch_type ci.(ci_ind) mdecl idecl p' br'
        (case_predicate_term ci mdecl idecl p') k cdecl).2 nty s ×
    normal_derivation Σ (nj_branches Γ ci mdecl idecl p' (S k) ctors brs' nbs).
Proof using Type.
  intro h. inversion h; subst.
  eexists _, _, _, _, _. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|].
  split; eassumption.
Qed.

Lemma K_branches_nil {Γ ci mdecl idecl p k} :
  K_prop (nj_branches Γ ci mdecl idecl p k [] [] nfNil).
Proof using Type.
  intros Δ' p' brs' nbs' w w' hctx h D'.
  inversion h; subst. rw (branches_nil_right D'). reflexivity.
Qed.

Lemma K_branches_cons {Γ ci mdecl idecl p k cdecl ctors br brs s nctx nty nb nbs} :
  deep_type Σ (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_predicate_term ci mdecl idecl p) k cdecl).1)
    (case_branch_type ci.(ci_ind) mdecl idecl p br
      (case_predicate_term ci mdecl idecl p) k cdecl).2 nty s ->
  deep_normal Σ (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_predicate_term ci mdecl idecl p) k cdecl).1) br.(bbody) nb
    (case_branch_type ci.(ci_ind) mdecl idecl p br
      (case_predicate_term ci mdecl idecl p) k cdecl).2 nty s ->
  K_prop (nj_context Γ (case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_predicate_term ci mdecl idecl p) k cdecl).1 nctx) ->
  K_prop (nj_type (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_predicate_term ci mdecl idecl p) k cdecl).1)
    (case_branch_type ci.(ci_ind) mdecl idecl p br
      (case_predicate_term ci mdecl idecl p) k cdecl).2 nty s) ->
  K_prop (nj_normal (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_predicate_term ci mdecl idecl p) k cdecl).1) br.(bbody) nb
    (case_branch_type ci.(ci_ind) mdecl idecl p br
      (case_predicate_term ci mdecl idecl p) k cdecl).2 nty s) ->
  K_prop (nj_branches Γ ci mdecl idecl p (S k) ctors brs nbs) ->
  K_prop (nj_branches Γ ci mdecl idecl p k (cdecl :: ctors) (br :: brs)
    (nfCons (nfBranch nctx nty nb) nbs)).
Proof using wfΣ.
  intros hT hb IHctx IHT IHb IHr Δ' p' brs' nbs' w w' hctx h D'.
  inversion h as [|k0 cdecl0 ctors0 br0 br'0 brs0 brs'0 hcs hcT hcb hrest]; subst.
  destruct (branches_cons_right D') as (nctx' & nty' & nb' & nbs'0 & s' & -> & Dc' & DT' & Db' & Dr').
  pose proof (wx := typing_wf_local (deep_type_typing _ _ _ _ _ hT)).
  pose proof (wx' := typing_wf_local (deep_type_typing _ _ _ _ _ DT')).
  pose proof (ec := IHctx Δ' _ nctx' w w' hctx wx wx' hcs Dc').
  pose proof (hctxx := ctx_rel_of_ctxs hctx wx wx' hcs).
  pose proof (eT := (IHT _ _ _ nty' s' wx wx' hctxx hcT whred_refl
    (deep_type_typing _ _ _ _ _ hT) DT').1).
  pose proof (eb := (IHb _ _ _ _ nb' nty' s' wx wx' hctxx hcb whred_refl
    (deep_normal_typing _ _ _ _ _ _ hb).2 hcT Db').1).
  pose proof (er := IHr Δ' p' brs'0 nbs'0 w w' hctx hrest Dr').
  cbn [normal_form_eqb]. now rw ec eT eb er.
Qed.

(** ** Mutual fixpoints *)

(** Lifting related terms over two appended contexts of the same length. *)
Lemma clos_rel_lift_ctx {Γ Δ' A A'} : forall Ξ Ξ', #|Ξ| = #|Ξ'| ->
  wf_local Σ (Γ ,,, Ξ) -> wf_local Σ (Δ' ,,, Ξ') -> clos_rel Σ Γ Δ' A A' ->
  clos_rel Σ (Γ ,,, Ξ) (Δ' ,,, Ξ') (lift0 #|Ξ| A) (lift0 #|Ξ'| A').
Proof using wfΣ.
  intro Ξ. induction Ξ as [|d Ξ IH]; intros [|d' Ξ'] el w w' h; cbn in el; try discriminate el.
  - cbn. replace (lift0 0 A) with A by now sigma. replace (lift0 0 A') with A' by now sigma. exact h.
  - injection el as el. cbn [length].
    replace (lift0 (S #|Ξ|) A) with (lift0 #|Ξ| A).[↑] by now sigma.
    replace (lift0 (S #|Ξ'|) A') with (lift0 #|Ξ'| A').[↑] by now sigma.
    exact (clos_rel_shift w w' (IH Ξ' el (wf_local_app_l Σ (Γ ,,, Ξ) [d] w)
      (wf_local_app_l Σ (Δ' ,,, Ξ') [d'] w') h)).
Qed.

Lemma K_mfix_nil {Γ Ξ} : K_prop (nj_mfix Γ Ξ [] nfNil).
Proof using Type.
  intros Δ' Ξ' ds' nds' w w' hctx wx wx' hctxx hm D'.
  inversion hm; subst. inversion D'; subst. reflexivity.
Qed.

Lemma K_mfix_cons {Γ Ξ d ds s nty nty_lift nb nds} :
  deep_type Σ Γ d.(dtype) nty s ->
  normal_derivation Σ (nj_normal (Γ ,,, Ξ) d.(dbody) nb (lift0 #|Ξ| d.(dtype)) nty_lift s) ->
  K_prop (nj_type Γ d.(dtype) nty s) ->
  K_prop (nj_normal (Γ ,,, Ξ) d.(dbody) nb (lift0 #|Ξ| d.(dtype)) nty_lift s) ->
  K_prop (nj_mfix Γ Ξ ds nds) ->
  K_prop (nj_mfix Γ Ξ (d :: ds)
    (nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg) nty nb) nds)).
Proof using wfΣ.
  intros hty hb IHt IHb IHr Δ' Ξ' ds' nds' w w' hctx wx wx' hctxx hm D'.
  inversion hm as [|d0 d' ds0 ds'' hd hrest]; subst.
  destruct hd as (er & ea & hct & hcb).
  inversion D'; subst.
  match goal with ht' : normal_derivation _ (nj_type Δ' (dtype d') ?n1 ?s1),
    hb' : normal_derivation _ (nj_normal _ (dbody d') ?n2 _ ?n3 _),
    hr' : normal_derivation _ (nj_mfix Δ' Ξ' ds'' ?n4) |- _ =>
    rename ht' into Dt'; rename hb' into Db'; rename hr' into Dr' end.
  destruct (IHt Δ' _ _ _ _ w w' hctx hct whred_refl (deep_type_typing _ _ _ _ _ hty) Dt') as [et _].
  assert (el : #|Ξ| = #|Ξ'|).
  { pose proof hctxx.1 as e1. pose proof hctx.1 as e2. rw !app_context_length in e1. lia. }
  pose proof (hcA := clos_rel_lift_ctx Ξ Ξ' el wx wx' hct).
  destruct (IHb _ _ _ _ _ _ _ wx wx' hctxx hcb whred_refl (deep_normal_typing _ _ _ _ _ _ hb).2
    hcA Db') as [eb _].
  pose proof (IHr _ _ _ _ w w' hctx wx wx' hctxx hrest Dr') as er0.
  cbn [normal_form_eqb]. rw er ea !eqb_refl et eb er0. reflexivity.
Qed.

(** The telescopes of two instances are related when the two source spines
    have equal normal forms: each product and each argument is an instance
    of sources whose normal forms the spines record. *)
Lemma tele_rel_of_sources {Δ Δ' Ξ Ξ' σ σ'} (w : wf_local Σ Δ) (w' : wf_local Σ Δ')
  (el : #|Ξ| = #|Ξ'|) (hs : Σ ;;; Δ ⊢ σ : Ξ) (hs' : Σ ;;; Δ' ⊢ σ' : Ξ')
  (hr : clos_sub Σ Δ Δ' σ σ') {j} (D0 : normal_derivation Σ j) :
  forall T0 args0 ns0 Tres0, j = nj_spine Ξ T0 args0 ns0 Tres0 ->
  forall T0' args0' ns0' Tres0', normal_derivation Σ (nj_spine Ξ' T0' args0' ns0' Tres0') ->
  normal_form_eqb Σ ns0 ns0' = true ->
  tele_rel Δ Δ' T0.[σ] T0'.[σ'] (map (inst σ) args0) (map (inst σ') args0') ×
  All2 (clos_rel Σ Δ Δ') (map (inst σ) args0) (map (inst σ') args0').
Proof using wfΣ norm hirr.
  induction D0; intros T00 args00 ns00 Tres00 ej; try discriminate ej; noconf ej;
    intros T0' args0' ns0' Tres0' D0' e.
  - (* nil *)
    destruct args0' as [|a' rest]; [split; constructor|]. exfalso.
    destruct (spine_cons_right D0' _ _ _ _ _ _ eq_refl)
      as (? & ? & ? & ? & ? & ? & ? & ? & ? & _ & -> & _). discriminate e.
  - (* cons *)
    destruct args0' as [|a' rest].
    { exfalso. rw (spine_nil_right D0' _ _ _ _ eq_refl) in e. discriminate e. }
    destruct (spine_cons_right D0' _ _ _ _ _ _ eq_refl)
      as (na' & A' & B' & n' & nA' & nB' & s' & s2' & ns' & r0' & -> & ha' & hB' & Dr').
    cbn [normal_form_eqb] in e.
    move/andP: e => [/andP [/andP [/andP [er eA] eB] en] ens]. apply eqb_eq in er.
    pose proof (wext := wf_local_vass_inst w hs (typing_wf_local (deep_type_typing _ _ _ _ _ D0_2))).
    pose proof (wext' := wf_local_vass_inst w' hs' (typing_wf_local (deep_type_typing _ _ _ _ _ hB'))).
    pose proof (whred_inst w' hs' (hirr _ _ _ w' hs') r0') as r0i. cbn in r0i.
    pose proof (hca := clos_rel_of_normal w w' el hs hs' hr D0_1 ha' en eA).
    pose proof (IHD0_3 _ _ _ _ eq_refl _ _ _ _ Dr' ens) as [IH IHa].
    cbn [map]. split; [|constructor; [exact hca|exact IHa]].
    eapply (tr_cons Δ Δ' _ _ na na' A.[σ] A'.[σ'] B.[up 1 σ] B'.[up 1 σ']).
    + cbn. apply whred_refl.
    + exact r0i.
    + exact er.
    + exact (cr_clos Σ Δ Δ' Ξ Ξ' A A' σ σ' el
        (nfr_type Σ _ _ _ _ _ _ _ _ (deep_normal_boundary _ _ _ _ _ _ _ D0_1)
          (deep_normal_boundary _ _ _ _ _ _ _ ha') eA) hs hs' hr).
    + replace B.[up 1 σ] with B.[⇑ σ] by (apply inst_ext; symmetry; apply up_Up).
      replace B'.[up 1 σ'] with B'.[⇑ σ'] by (apply inst_ext; symmetry; apply up_Up).
      refine (cr_clos Σ _ _ (Ξ ,, vass na A) (Ξ' ,, vass na' A') B B' (⇑ σ) (⇑ σ') _
        (nfr_type Σ _ _ _ _ _ _ _ _ D0_2 hB' eB)
        (well_subst_Up wext hs) (well_subst_Up wext' hs') (clos_sub_up wext wext' hr)).
      cbn. now rw el.
    + exact (ar_clos _ _ _ _ _ _ hca).
    + intros _. rw !PCUICInstConv.subst10_inst in IH.
      replace B.[up 1 σ] with B.[⇑ σ] by (apply inst_ext; symmetry; apply up_Up).
      replace B'.[up 1 σ'] with B'.[⇑ σ'] by (apply inst_ext; symmetry; apply up_Up).
      exact IH.
  - (* let *)
    destruct (IHD0 _ _ _ _ eq_refl _ _ _ _ D0' e) as [IH IHa]. split; [|exact IHa].
    eapply tele_rel_expand_l; [|exact IH].
    exact (whred_inst w hs (hirr _ _ _ w hs) (whred1_whred (dn_zeta Σ _ _ _ _ _))).
  - (* step *)
    destruct (IHD0_2 _ _ _ _ eq_refl _ _ _ _ D0' e) as [IH IHa]. split; [|exact IHa].
    eapply tele_rel_expand_l; [|exact IH].
    exact (whred_inst w hs (hirr _ _ _ w hs) (whred1_whred D0_1)).
Qed.

(** ** Constructors *)

(** An instantiation keeps the head of a term whose head is not a variable. *)
Lemma head_var_none_head {v} : head_var v = None -> forall i, head v <> tRel i.
Proof using Type.
  induction v; cbn; intros e i0 e0; try discriminate; try (unfold head in e0; cbn in e0; discriminate).
  rw head_tapp in e0. exact (IHv1 e i0 e0).
Qed.

Lemma head_inst_none {v} σ : head_var v = None -> head v.[σ] = (head v).[σ].
Proof using Type.
  induction v; cbn; intro e; try discriminate; try reflexivity.
  rw !head_tapp. exact (IHv1 e).
Qed.

(** The derivation of a relevant constructor application at a type that is
    not a product: the constructor rule, or record eta. *)
Lemma deep_normal_construct_inv {Γ i k u args n G nG srt} :
  deep_normal Σ Γ (mkApps (tConstruct i k u) args) n G nG srt -> Sort.is_prop srt = false ->
  (forall na D C, whred Σ Γ G (tProd na D C) -> False) ->
  (∑ mdecl idecl cdecl ns T, declared_constructor Σ (i, k) mdecl idecl cdecl ×
    (n = nfConstruct i k (normal_instance u) ns) ×
    normal_derivation Σ (nj_spine Γ (type_of_constructor mdecl cdecl (i, k) u) args ns T)) +
  (∑ p mdecl idecl cdecl pdecl u0 args0 ns, declared_projection Σ p mdecl idecl cdecl pdecl ×
    (n = nfConstruct p.(proj_ind) 0 (normal_instance u0) ns) ×
    whred Σ Γ G (mkApps (tInd p.(proj_ind) u0) args0)).
Proof using wfΣ.
  intros h p hnp. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ _ ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) (dn_whnf_construct Σ Γ i k u args)) as ee;
    subst t end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  all: try solve [exfalso; match goal with e : mkApps _ _ = mkApps _ _ |- _ =>
    apply (f_equal head) in e; rw !head_mkApps in e; discriminate e end].
  - exfalso. eapply hnp. eassumption.
  - left.
    match goal with e : mkApps (tConstruct _ _ _) _ = mkApps (tConstruct i k u) args |- _ =>
      destruct (mkApps_eq_inj e eq_refl eq_refl) as [e1 ->]; injection e1 as -> -> -> end.
    eexists _, _, _, _, _. split; [eassumption|]. split; [reflexivity|eassumption].
  - right. eexists _, _, _, _, _, _, _, _. split; [eassumption|]. split; [reflexivity|eassumption].
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as ee;
      rw head_mkApps in ee; discriminate ee end.
Qed.

Lemma type_whnf_ind_inv {Γ i u args n s} :
  normal_derivation Σ (nj_type_whnf Γ (mkApps (tInd i u) args) n s) ->
  ∑ ns, n = nfInd i (normal_instance u) ns.
Proof using wfΣ.
  intro h. inversion h; subst.
  all: try solve [exfalso; solve_discr].
  - match goal with e : mkApps (tInd _ _) _ = mkApps (tInd i u) args |- _ =>
      apply (f_equal head) in e; rw !head_mkApps in e; cbn in e; injection e as -> -> end.
    now eexists.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ (mkApps (tInd _ _) _) _ _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as ee;
      rw head_mkApps in ee; discriminate ee end.
Qed.

(** A weak-head normal relevant term whose normal form is a constructor one
    is a constructor application, or a term at a record type on the same
    inductive. *)
Lemma deep_normal_nfConstruct_inv {Γ t i k nu ns G nG srt} :
  deep_normal Σ Γ t (nfConstruct i k nu ns) G nG srt -> Sort.is_prop srt = false ->
  whnf Σ Γ t ->
  (∑ u args mdecl idecl cdecl T, (t = mkApps (tConstruct i k u) args) ×
    (nu = normal_instance u) × declared_constructor Σ (i, k) mdecl idecl cdecl ×
    normal_derivation Σ (nj_spine Γ (type_of_constructor mdecl cdecl (i, k) u) args ns T)) +
  (∑ p mdecl idecl cdecl pdecl, declared_projection Σ p mdecl idecl cdecl pdecl ×
    (p.(proj_ind) = i)).
Proof using wfΣ.
  intros h p hw. unfold deep_normal in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ t ?t'), vt : normal_derivation _ (nj_whnf _ ?t') |- _ =>
    pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) hw) as ee; subst t' end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  - left. eexists _, _, _, _, _, _. split; [reflexivity|]. split; [reflexivity|]. split; eassumption.
  - right. eexists _, _, _, _, _. split; [eassumption|reflexivity].
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ _ (nfConstruct _ _ _ _) _ _) |- _ =>
      pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end.
Qed.

(** Terms: a constructor application, at an inductive type without
    projections. Both sides are instances of constructor sources, whose
    spines relate the telescopes of the two instances. *)
Lemma K_normal_construct {Γ i k u args mdecl idecl cdecl v params T ns nI s} :
  declared_constructor Σ (i, k) mdecl idecl cdecl -> idecl.(ind_projs) = [] ->
  normal_derivation Σ (nj_type_whnf Γ (mkApps (tInd i v) params) nI s) ->
  K_prop (nj_type_whnf Γ (mkApps (tInd i v) params) nI s) ->
  K_prop (nj_spine Γ (type_of_constructor mdecl cdecl (i, k) u) args ns T) ->
  K_whnf_prop Γ (mkApps (tConstruct i k u) args) (nfConstruct i k (normal_instance u) ns)
    (mkApps (tInd i v) params) nI s.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros hdc hprojs hI IHI IHs Δ' T_ T_' A_ A_' n' nA' s' w w' hctx hc rT vW hT hA_ rA vA cA
    hcA p D'.
  assert (hnr : not_record Σ (mkApps (tInd i v) params)).
  { intros i0 u0 a0 md id e0 hd0. apply (f_equal head) in e0. rw !head_mkApps in e0. cbn in e0.
    injection e0 as <- _. destruct (declared_inductive_uniq (proj1 hdc) hd0) as [_ <-].
    exact hprojs. }
  assert (hnpI : forall na0 D0 C0, mkApps (tInd i v) params <> tProd na0 D0 C0)
    by (intros na0 D0 C0 e0; solve_discr).
  pose proof (hrigW := (term_sim_hyp (whred_typing gaps hHead hT rT) hA_ p rA vA hnpI hnr
    (deep_normal_typing _ _ _ _ _ _ D').2).1).
  destruct (whnf_prelude w w' hctx hc rT vW hT hA_ rA vA hcA p D' hnpI hnr)
    as (W' & A0' & hh & hhA & vW' & vA0' & rA' & DW & DA).
  destruct (IHI Δ' A0' nA' s' w w' hctx hhA DA) as [eA es].
  pose proof (is_prop_eqb es p) as p'. split; [|exact eA].
  (* no record on this inductive *)
  assert (norec : forall pr md id cd pd, declared_projection Σ pr md id cd pd ->
    pr.(proj_ind) = i -> False).
  { intros pr md id cd pd hdp <-. destruct (record_has_projs hdp) as [hi hne]. apply hne.
    destruct (declared_inductive_uniq (proj1 hdc) hi) as [_ <-]. exact hprojs. }
  (* the presentation is an instance of rigid sources *)
  remember (mkApps (tConstruct i k u) args) as W eqn:eW.
  destruct hh as [sa sb esab|naa naa' Aa Aa' Ba Ba' era hcAa hcBa|N N' hN
                 |Ξ Ξ' v0 v0' σ σ' hv hv' hn el hs hs' hr hwv].
  1-2: exfalso; solve_discr.
  1:{ exfalso. destruct (neutral_rel_atom hN) as [ei _].
      rw eW atom_head_mkApps in ei. discriminate ei. }
  (* the left source is the constructor applied *)
  assert (ev0 : ∑ args0, (v0 = mkApps (tConstruct i k u) args0) × (args = map (inst σ) args0)).
  { destruct hv as [hd|hne ev].
    - destruct hd as [i0 u0 a0|i0 k0 u0 a0|mf0 id0 a0]; rw inst_mkApps in eW; cbn in eW;
        destruct (mkApps_eq_inj eW eq_refl eq_refl) as [e1 e2]; try discriminate e1.
      injection e1 as -> -> ->. exists a0. split; [reflexivity|now symmetry].
    - exfalso. pose proof (head_inst_none σ (atom_false_head_var ev)) as eh. rw eW head_mkApps in eh.
      destruct (head v0) eqn:ehd; cbn in eh; try discriminate eh.
      + exact (head_var_none_head (atom_false_head_var ev) _ ehd).
      + pose proof (deep_whne_not_whnf_former hne) as ee. rw ehd in ee. discriminate ee. }
  destruct ev0 as (args0 & -> & ->). clear eW.
  destruct hn as [G G' n0 n0' nG nG' srt0 srt0' p0 p0' h0 h0' e0 eG0|n0 n0' srt0 srt0' h0 h0' e0].
  2:{ exfalso. destruct (deep_type_data (ds_construct i k u args0) h0) as (i1 & u1 & a1 & ns1 & e1 & _).
      apply (f_equal head) in e1. rw !head_mkApps in e1. discriminate e1. }
  assert (hnpG : forall na D C, whred Σ Ξ G (tProd na D C) -> False).
  { intros na D C rG. pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. cbn in rGi.
    exact (rigid_not_product hInj gaps htel hrigW
      (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h0).2) rGi). }
  destruct (deep_normal_construct_inv h0 p0 hnpG)
    as [(md0 & id0 & cd0 & ns0 & T0s & hdc0 & -> & D0)
       |(pr & md & id & cd & pd & u1 & a1 & ns1 & hdp & _ & rGrec)].
  2:{ exfalso. pose proof (whred_inst w hs (hirr _ _ _ w hs) rGrec) as rGi.
      rw inst_mkApps in rGi. cbn in rGi. destruct (record_has_projs hdp) as [hi hne]. apply hne.
      exact (rigid_not_record hInj gaps htel hrigW
        (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h0).2) rGi hi). }
  destruct (declared_constructor_uniq hdc hdc0) as [<- [<- <-]].
  (* the right source is the same constructor applied *)
  destruct n0' as [| | | | | | |i' k' nu' ns0'| | | | | | | | | | | | |]; try discriminate e0.
  cbn [normal_form_eqb] in e0.
  move/andP: e0 => [/andP [/andP [ei ek] eu] ens0]. apply eqb_eq in ei. apply eqb_eq in ek.
  subst i' k'.
  assert (hwv0' : whnf Σ Ξ' v0').
  { destruct hv' as [hd'|hne' _];
      [destruct hd'; [apply dn_whnf_ind|apply dn_whnf_construct|apply dn_whnf_cofix]
      |now apply dn_whnf_ne]. }
  destruct (deep_normal_nfConstruct_inv h0' p0' hwv0')
    as [(u' & args0' & md' & id' & cd' & T0s' & -> & -> & hdc' & D0')
       |(pr & md & id & cd & pd & hdp & epr)]; [|exfalso; exact (norec _ _ _ _ _ hdp epr)].
  destruct (declared_constructor_uniq hdc hdc') as [<- [<- <-]].
  pose proof (tele_rel_of_sources w w' el hs hs' hr D0 _ _ _ _ eq_refl _ _ _ _ D0' ens0) as [htele hargs].
  (* the right derivation is the constructor rule *)
  assert (hnp' : forall na D C, whred Σ Δ' A_' (tProd na D C) -> False).
  { intros na D C r0.
    pose proof (deep_whnf_unique_det rA' vA0' r0 (dn_whnf_prod Σ Δ' na D C)) as e1. subst A0'.
    destruct (head_rel_right_prod hhA) as (na1 & A1 & B1 & e2). solve_discr. }
  rw inst_mkApps in DW. cbn in DW.
  destruct (deep_normal_construct_inv DW p' hnp')
    as [(md1 & id1 & cd1 & ns1 & T1 & hdc1 & -> & D1)
       |(pr & md & id & cd & pd & u1 & a1 & ns1 & hdp & _ & rrec)].
  2:{ exfalso.
      pose proof (deep_whnf_unique_det rA' vA0' rrec (dn_whnf_ind Σ Δ' _ _ _)) as e1. subst A0'.
      destruct (deep_type_ind_inv DA) as [nsA ->]. destruct (type_whnf_ind_inv hI) as [nsI ->].
      cbn [normal_form_eqb] in eA. move/andP: eA => [/andP [ei _] _]. apply eqb_eq in ei.
      exact (norec _ _ _ _ _ hdp (eq_sym ei)). }
  destruct (declared_constructor_uniq hdc hdc1) as [<- [<- <-]].
  (* the type of a constructor is closed *)
  pose proof (PCUICClosedTyp.declared_constructor_closed_type (u := u) hdc) as cl.
  pose proof (PCUICClosedTyp.declared_constructor_closed_type (u := u') hdc) as cl'.
  rw (PCUICInstConv.inst_closed0 σ _ cl) (PCUICInstConv.inst_closed0 σ' _ cl') in htele.
  pose proof (IHs Δ' _ _ _ ns1 T1 w w' hctx htele whred_refl D1) as ens.
  cbn [normal_form_eqb]. rw !eqb_refl eu ens. reflexivity.
Qed.

(** ** Cofixpoints *)

Lemma rename_add_lift0 n t : rename (Nat.add n) t = lift0 n t.
Proof using Type. rw lift_rename. apply rename_ext. intro i. reflexivity. Qed.

Lemma nth_error_some_nonnil {A} {l : list A} {n x} : nth_error l n = Some x -> l <> [].
Proof using Type. intros e ->. destruct n; discriminate e. Qed.

(** Lifting related substitutions under two appended contexts. *)
Lemma clos_sub_up_ctx {Δ Δ' σ σ' Θ1 Θ1' n} : #|Θ1| = n -> #|Θ1'| = n ->
  wf_local Σ (Δ ,,, Θ1) -> wf_local Σ (Δ' ,,, Θ1') -> clos_sub Σ Δ Δ' σ σ' ->
  clos_sub Σ (Δ ,,, Θ1) (Δ' ,,, Θ1') (up n σ) (up n σ').
Proof using wfΣ.
  intros e1 e2 w w' h x. unfold up. destruct (n <=? x); [|apply cr_rel].
  rw !rename_add_lift0.
  pose proof (clos_rel_lift_ctx Θ1 Θ1' (eq_trans e1 (eq_sym e2)) w w' (h (x - n))) as H.
  rw e1 e2 in H. exact H.
Qed.

(** Two contexts extended by assumptions whose types are related. *)
Lemma ctx_rel_app_assum {Γ Δ' Ξ Ξ'} :
  ctx_rel (Σ := Σ) Γ Δ' -> wf_local Σ (Γ ,,, Ξ) -> wf_local Σ (Δ' ,,, Ξ') -> #|Ξ| = #|Ξ'| ->
  All (fun d => decl_body d = None) Ξ -> All (fun d => decl_body d = None) Ξ' ->
  (forall i d d', nth_error Ξ i = Some d -> nth_error Ξ' i = Some d' ->
    clos_rel Σ (Γ ,,, Ξ) (Δ' ,,, Ξ') (lift0 (S i) d.(decl_type)) (lift0 (S i) d'.(decl_type))) ->
  ctx_rel (Σ := Σ) (Γ ,,, Ξ) (Δ' ,,, Ξ').
Proof using wfΣ.
  intros (el & hb & hb' & ht) w w' eΞ aΞ aΞ' hty.
  assert (lift_split : forall n j t, n <= j -> lift0 (S j) t = lift0 n (lift0 (S (j - n)) t)).
  { intros n j t hj. rw simpl_lift; [lia|lia|]. f_equal. lia. }
  split; [|split; [|split]].
  - rw !app_context_length. lia.
  - intros j b e. unfold app_context in e.
    destruct (lt_dec j #|Ξ|) as [hj|hj]; [|apply Nat.nlt_ge in hj].
    + exfalso. rw nth_error_app_lt in e; [exact hj|].
      destruct (nth_error Ξ j) as [d|] eqn:ed; cbn in e; [|discriminate e].
      pose proof (nth_error_all ed aΞ) as hn. cbn in hn. rw hn in e. discriminate e.
    + rw nth_error_app_ge in e; [exact hj|].
      destruct (hb _ _ e) as (b' & e' & hc). exists b'. split.
      * unfold app_context. rw nth_error_app_ge; [lia|]. now rw -eΞ.
      * rw (lift_split #|Ξ| j b hj) (lift_split #|Ξ'| j b' ltac:(lia)).
        replace (j - #|Ξ'|) with (j - #|Ξ|) by lia.
        exact (clos_rel_lift_ctx Ξ Ξ' eΞ w w' hc).
  - intros j b' e. unfold app_context in e.
    destruct (lt_dec j #|Ξ'|) as [hj|hj]; [|apply Nat.nlt_ge in hj].
    + exfalso. rw nth_error_app_lt in e; [exact hj|].
      destruct (nth_error Ξ' j) as [d|] eqn:ed; cbn in e; [|discriminate e].
      pose proof (nth_error_all ed aΞ') as hn. cbn in hn. rw hn in e. discriminate e.
    + rw nth_error_app_ge in e; [exact hj|].
      destruct (hb' _ _ e) as [b eb]. exists b. unfold app_context.
      rw nth_error_app_ge; [lia|]. now rw eΞ.
  - intros j d d' e e'. unfold app_context in e, e'.
    destruct (lt_dec j #|Ξ|) as [hj|hj]; [|apply Nat.nlt_ge in hj].
    + rw nth_error_app_lt in e; [exact hj|]. rw nth_error_app_lt in e'; [lia|].
      exact (hty j d d' e e').
    + rw nth_error_app_ge in e; [exact hj|]. rw nth_error_app_ge in e'; [lia|].
      rw -eΞ in e'. pose proof (ht _ _ _ e e') as hc.
      rw (lift_split #|Ξ| j _ hj) (lift_split #|Ξ'| j _ ltac:(lia)).
      replace (j - #|Ξ'|) with (j - #|Ξ|) by lia.
      exact (clos_rel_lift_ctx Ξ Ξ' eΞ w w' hc).
Qed.

(** The fixpoint contexts of related mutual fixpoints are related. *)
Lemma ctx_rel_fix_context {Γ Δ' Ξ Ξ' m m'} :
  ctx_rel (Σ := Σ) Γ Δ' -> wf_local Σ (Γ ,,, fix_context m) -> wf_local Σ (Δ' ,,, fix_context m') ->
  mfix_rel Γ Δ' Ξ Ξ' m m' -> ctx_rel (Σ := Σ) (Γ ,,, fix_context m) (Δ' ,,, fix_context m').
Proof using wfΣ.
  intros hctx w w' hm. pose proof (el := All2_length hm).
  apply (ctx_rel_app_assum hctx w w').
  - now rw !fix_context_length.
  - exact PCUICFixContext.fix_context_assumptions.
  - exact PCUICFixContext.fix_context_assumptions.
  - intros i d d' e e'.
    assert (hi : i < #|m|) by (apply nth_error_Some_length in e; now rw fix_context_length in e).
    destruct (PCUICFixContext.fix_context_nth_error hi) as (d0 & e0 & e0').
    rw e0' in e. injection e as <-.
    destruct (PCUICFixContext.fix_context_nth_error (mfix := m') (n := i) ltac:(lia)) as (d0' & e1 & e1').
    rw e1' in e'. injection e' as <-.
    assert (e1r : nth_error m' (#|m| - S i) = Some d0') by now rw el.
    destruct (All2_nth_error _ _ _ hm e0 e1r) as (_ & _ & hct & _).
    cbn [decl_type vass].
    replace (lift0 (S i) (lift0 (#|m| - S i) (dtype d0))) with (lift0 #|fix_context m| (dtype d0))
      by (rw simpl_lift; [lia|lia|]; f_equal; rw fix_context_length; lia).
    replace (lift0 (S i) (lift0 (#|m'| - S i) (dtype d0'))) with (lift0 #|fix_context m'| (dtype d0'))
      by (rw simpl_lift; [lia|lia|]; f_equal; rw fix_context_length; lia).
    exact (clos_rel_lift_ctx (fix_context m) (fix_context m') ltac:(now rw !fix_context_length) w w' hct).
Qed.

Lemma mfix_nil_right {Γ Ξ n} : normal_derivation Σ (nj_mfix Γ Ξ [] n) -> n = nfNil.
Proof using Type. intro h. inversion h; reflexivity. Qed.

Lemma mfix_cons_right {Γ Ξ d ds n} : normal_derivation Σ (nj_mfix Γ Ξ (d :: ds) n) ->
  ∑ nty ntl nb nds s, (n = nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg) nty nb) nds) ×
    deep_type Σ Γ d.(dtype) nty s × deep_normal Σ (Γ ,,, Ξ) d.(dbody) nb (lift0 #|Ξ| d.(dtype)) ntl s ×
    normal_derivation Σ (nj_mfix Γ Ξ ds nds).
Proof using Type.
  intro h. inversion h; subst. eexists _, _, _, _, _. split; [reflexivity|].
  split; [eassumption|]. split; eassumption.
Qed.

Lemma mfix_wf {Γ Ξ ds nds} : normal_derivation Σ (nj_mfix Γ Ξ ds nds) -> ds <> [] ->
  wf_local Σ (Γ ,,, Ξ).
Proof using wfΣ.
  intros h hne. destruct ds as [|d ds]; [congruence|].
  destruct (mfix_cons_right h) as (? & ? & ? & ? & ? & _ & _ & Db & _).
  exact (typing_wf_local (deep_normal_typing _ _ _ _ _ _ Db).2).
Qed.

(** Instances of mutual fixpoints whose sources have equal normal forms are
    related: the types are instances of related sources, and so are the
    bodies, under the lifted substitutions. *)
Lemma mfix_rel_of_sources {Δ Δ' Ξ Ξ' Θ Θ' σ σ'} (w : wf_local Σ Δ) (w' : wf_local Σ Δ')
  (el : #|Ξ| = #|Ξ'|) (eΘ : #|Θ| = #|Θ'|) (hs : Σ ;;; Δ ⊢ σ : Ξ) (hs' : Σ ;;; Δ' ⊢ σ' : Ξ')
  (hr : clos_sub Σ Δ Δ' σ σ')
  (wX : wf_local Σ (Δ ,,, inst_context σ Θ)) (wX' : wf_local Σ (Δ' ,,, inst_context σ' Θ')) :
  forall ds nds, normal_derivation Σ (nj_mfix Ξ Θ ds nds) ->
  forall ds' nds', normal_derivation Σ (nj_mfix Ξ' Θ' ds' nds') -> normal_form_eqb Σ nds nds' = true ->
  mfix_rel Δ Δ' (inst_context σ Θ) (inst_context σ' Θ')
    (map (map_def (inst σ) (inst (up #|Θ| σ))) ds) (map (map_def (inst σ') (inst (up #|Θ'| σ'))) ds').
Proof using wfΣ norm.
  induction ds as [|d ds IH]; intros nds D ds' nds' D' e.
  - rw (mfix_nil_right D) in e. destruct ds' as [|d' ds'']; [constructor|].
    destruct (mfix_cons_right D') as (? & ? & ? & ? & ? & -> & _). discriminate e.
  - destruct (mfix_cons_right D) as (nty & ntl & nb & nds0 & s & -> & Dt & Db & Dr).
    destruct ds' as [|d' ds'']; [rw (mfix_nil_right D') in e; discriminate e|].
    destruct (mfix_cons_right D') as (nty' & ntl' & nb' & nds0' & s' & -> & Dt' & Db' & Dr').
    cbn [normal_form_eqb] in e. move/andP: e => [/andP [/andP [/andP [er ei] et] eb] ens].
    apply eqb_eq in er. apply eqb_eq in ei.
    cbn [map]. constructor; [|exact (IH _ Dr _ _ Dr' ens)].
    cbn. split; [exact er|]. split; [exact ei|]. split.
    + exact (cr_clos Σ Δ Δ' Ξ Ξ' _ _ σ σ' el (nfr_type Σ _ _ _ _ _ _ _ _ Dt Dt' et) hs hs' hr).
    + pose proof (wb := typing_wf_local (deep_normal_typing _ _ _ _ _ _ Db).2).
      pose proof (wb' := typing_wf_local (deep_normal_typing _ _ _ _ _ _ Db').2).
      assert (eT : normal_form_eqb Σ ntl ntl' = true).
      { pose proof (deep_type_lift wb Dt) as L. pose proof (deep_type_lift wb' Dt') as L'.
        destruct (deep_type_ueq (uctx_refl _ _) (ueq_refl _ _) (deep_normal_boundary _ _ _ _ _ _ _ Db) L)
          as [e1 _].
        destruct (deep_type_ueq (uctx_refl _ _) (ueq_refl _ _) L' (deep_normal_boundary _ _ _ _ _ _ _ Db'))
          as [e2 _].
        rw -eΘ in e2.
        pose proof (rename_nf_eqb Σ (lift_renaming #|Θ| 0) nty nty' (lift_renaming_injective _)) as e3.
        rw et in e3.
        exact (normal_form_eqb_trans _ _ _ _ e1 (normal_form_eqb_trans _ _ _ _ e3 e2)). }
      assert (elx : #|Ξ ,,, Θ| = #|Ξ' ,,, Θ'|) by (rw !app_context_length; lia).
      exact (clos_rel_of_normal wX wX' elx
        (well_subst_app_up wX hs) (well_subst_app_up wX' hs')
        (eq_rect _ (fun k => clos_sub Σ _ _ (up #|Θ| σ) (up k σ'))
          (clos_sub_up_ctx (PCUICInstConv.inst_context_length _ _)
            (eq_trans (PCUICInstConv.inst_context_length _ _) (eq_sym eΘ)) wX wX' hr) _ eΘ)
        Db Db' eb eT).
Qed.

(** The derivation of a cofixpoint applied. *)
Lemma deep_normal_cofix_inv {Γ mfix idx args n G nG srt} :
  deep_normal Σ Γ (mkApps (tCoFix mfix idx) args) n G nG srt -> Sort.is_prop srt = false ->
  (forall na D C, whred Σ Γ G (tProd na D C) -> False) ->
  (∑ decl nds ns T, (nth_error mfix idx = Some decl) × (n = nfCoFix idx nds ns) ×
    normal_derivation Σ (nj_mfix Γ (fix_context mfix) mfix nds) ×
    normal_derivation Σ (nj_spine Γ decl.(dtype) args ns T)) +
  (∑ p mdecl idecl cdecl pdecl u0 args0 ns, declared_projection Σ p mdecl idecl cdecl pdecl ×
    (n = nfConstruct p.(proj_ind) 0 (normal_instance u0) ns) ×
    whred Σ Γ G (mkApps (tInd p.(proj_ind) u0) args0)).
Proof using wfΣ.
  intros h p hnp. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ _ ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) (dn_whnf_cofix Σ Γ mfix idx args)) as ee;
    subst t end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  all: try solve [exfalso; match goal with e : mkApps _ _ = mkApps _ _ |- _ =>
    apply (f_equal head) in e; rw !head_mkApps in e; discriminate e end].
  all: first
    [ solve [exfalso; eapply hnp; eassumption]
    | solve [right; eexists _, _, _, _, _, _, _, _; split; [eassumption|];
        split; [reflexivity|eassumption]]
    | solve [left; match goal with e : mkApps (tCoFix _ _) _ = mkApps (tCoFix _ _) _ |- _ =>
        destruct (mkApps_eq_inj e eq_refl eq_refl) as [e1 ->]; injection e1 as -> -> end;
        eexists _, _, _, _; split; [eassumption|]; split; [reflexivity|]; split; eassumption]
    | solve [exfalso; match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
        pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as ee;
        rw head_mkApps in ee; discriminate ee end] ].
Qed.

(** A weak-head normal relevant term whose normal form is a cofixpoint one is
    a cofixpoint applied. *)
Lemma deep_normal_nfCoFix_inv {Γ t idx nds ns G nG srt} :
  deep_normal Σ Γ t (nfCoFix idx nds ns) G nG srt -> Sort.is_prop srt = false -> whnf Σ Γ t ->
  ∑ mfix args decl T, (t = mkApps (tCoFix mfix idx) args) × (nth_error mfix idx = Some decl) ×
    normal_derivation Σ (nj_mfix Γ (fix_context mfix) mfix nds) ×
    normal_derivation Σ (nj_spine Γ decl.(dtype) args ns T).
Proof using wfΣ.
  intros h p hw. unfold deep_normal in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ t ?t'), vt : normal_derivation _ (nj_whnf _ ?t') |- _ =>
    pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) hw) as ee; subst t' end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: first
    [ solve [eexists _, _, _, _; split; [reflexivity|]; split; [eassumption|]; split; eassumption]
    | solve [exfalso; match goal with H : normal_derivation _ (nj_neutral _ _ (nfCoFix _ _ _) _ _) |- _ =>
        pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end] ].
Qed.

Lemma nf_eqb_cofix_inv {idx ds a n'} : normal_form_eqb Σ (nfCoFix idx ds a) n' = true ->
  ∑ ds' a', (n' = nfCoFix idx ds' a') × (normal_form_eqb Σ ds ds' = true) × (normal_form_eqb Σ a a' = true).
Proof using Type.
  intro e. destruct n'; try discriminate e. cbn [normal_form_eqb] in e.
  move/andP: e => [/andP [ei ed] ea]. apply eqb_eq in ei. subst.
  eexists _, _. split; [reflexivity|]. split; assumption.
Qed.

(** Terms: a cofixpoint applied, at an inductive type without projections.
    Both sides are instances of cofixpoint sources: the bodies and the
    spines are related through the sources. *)
Lemma K_normal_cofix {Γ mfix idx decl args i u params mdecl idecl nds ns T nI s} :
  nth_error mfix idx = Some decl -> declared_inductive Σ i mdecl idecl -> idecl.(ind_projs) = [] ->
  normal_derivation Σ (nj_type_whnf Γ (mkApps (tInd i u) params) nI s) ->
  normal_derivation Σ (nj_mfix Γ (fix_context mfix) mfix nds) ->
  K_prop (nj_type_whnf Γ (mkApps (tInd i u) params) nI s) ->
  K_prop (nj_mfix Γ (fix_context mfix) mfix nds) ->
  K_prop (nj_spine Γ decl.(dtype) args ns T) ->
  K_whnf_prop Γ (mkApps (tCoFix mfix idx) args) (nfCoFix idx nds ns) (mkApps (tInd i u) params) nI s.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros hnth hdi hprojs hI hm IHI IHm IHs Δ' T_ T_' A_ A_' n' nA' s' w w' hctx hc rT vW hT hA_ rA vA cA
    hcA p D'.
  assert (hnr : not_record Σ (mkApps (tInd i u) params)).
  { intros i0 u0 a0 md id e0 hd0. apply (f_equal head) in e0. rw !head_mkApps in e0. cbn in e0.
    injection e0 as <- _. destruct (declared_inductive_uniq hdi hd0) as [_ <-]. exact hprojs. }
  assert (hnpI : forall na0 D0 C0, mkApps (tInd i u) params <> tProd na0 D0 C0)
    by (intros na0 D0 C0 e0; solve_discr).
  pose proof (hrigW := (term_sim_hyp (whred_typing gaps hHead hT rT) hA_ p rA vA hnpI hnr
    (deep_normal_typing _ _ _ _ _ _ D').2).1).
  destruct (whnf_prelude w w' hctx hc rT vW hT hA_ rA vA hcA p D' hnpI hnr)
    as (W' & A0' & hh & hhA & vW' & vA0' & rA' & DW & DA).
  destruct (IHI Δ' A0' nA' s' w w' hctx hhA DA) as [eA es].
  pose proof (is_prop_eqb es p) as p'. split; [|exact eA].
  assert (norec : forall pr md id cd pd, declared_projection Σ pr md id cd pd ->
    pr.(proj_ind) = i -> False).
  { intros pr md id cd pd hdp <-. destruct (record_has_projs hdp) as [hi hne]. apply hne.
    destruct (declared_inductive_uniq hdi hi) as [_ <-]. exact hprojs. }
  remember (mkApps (tCoFix mfix idx) args) as W eqn:eW.
  destruct hh as [sa sb esab|naa naa' Aa Aa' Ba Ba' era hcAa hcBa|N N' hN
                 |Ξ Ξ' v0 v0' σ σ' hv hv' hn el hs hs' hr hwv].
  1-2: exfalso; solve_discr.
  1:{ exfalso. destruct (neutral_rel_atom hN) as [ei _].
      rw eW atom_head_mkApps in ei. discriminate ei. }
  (* the left source is a cofixpoint applied *)
  assert (ev0 : ∑ mfix0 args0, (v0 = mkApps (tCoFix mfix0 idx) args0) ×
    (mfix = map (map_def (inst σ) (inst (up #|mfix0| σ))) mfix0) × (args = map (inst σ) args0)).
  { destruct hv as [hd|hne ev].
    - destruct hd as [i0 u0 a0|i0 k0 u0 a0|mf0 id0 a0]; rw inst_mkApps in eW; cbn in eW;
        destruct (mkApps_eq_inj eW eq_refl eq_refl) as [e1 e2]; try discriminate e1.
      injection e1 as e3 e4. subst. exists mf0, a0. split; [reflexivity|]. split; reflexivity.
    - exfalso. pose proof (head_inst_none σ (atom_false_head_var ev)) as eh. rw eW head_mkApps in eh.
      destruct (head v0) eqn:ehd; cbn in eh; try discriminate eh.
      + exact (head_var_none_head (atom_false_head_var ev) _ ehd).
      + pose proof (deep_whne_not_whnf_former hne) as ee. rw ehd in ee. discriminate ee. }
  destruct ev0 as (mfix0 & args0 & -> & -> & ->). clear eW.
  destruct hn as [G G' n0 n0' nG nG' srt0 srt0' p0 p0' h0 h0' e0 eG0|n0 n0' srt0 srt0' h0 h0' e0].
  2:{ exfalso. destruct (deep_type_data (ds_cofix mfix0 idx args0) h0) as (i1 & u1 & a1 & ns1 & e1 & _).
      apply (f_equal head) in e1. rw !head_mkApps in e1. discriminate e1. }
  assert (hnpG : forall na D C, whred Σ Ξ G (tProd na D C) -> False).
  { intros na D C rG. pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. cbn in rGi.
    exact (rigid_not_product hInj gaps htel hrigW
      (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h0).2) rGi). }
  destruct (deep_normal_cofix_inv h0 p0 hnpG)
    as [(decl0 & nds0 & ns0 & T0s & hnth0 & -> & Dm0 & D0)
       |(pr & md & id & cd & pd & u1 & a1 & ns1 & hdp & _ & rGrec)].
  2:{ exfalso. pose proof (whred_inst w hs (hirr _ _ _ w hs) rGrec) as rGi.
      rw inst_mkApps in rGi. cbn in rGi. destruct (record_has_projs hdp) as [hi hne]. apply hne.
      exact (rigid_not_record hInj gaps htel hrigW
        (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h0).2) rGi hi). }
  (* the right source is a cofixpoint applied, with equal normal forms *)
  destruct (nf_eqb_cofix_inv e0) as (nds0' & ns0' & -> & enm & ens0).
  assert (hwv0' : whnf Σ Ξ' v0').
  { destruct hv' as [hd'|hne' _];
      [destruct hd'; [apply dn_whnf_ind|apply dn_whnf_construct|apply dn_whnf_cofix]
      |now apply dn_whnf_ne]. }
  destruct (deep_normal_nfCoFix_inv h0' p0' hwv0')
    as (mfix0' & args0' & decl0' & T0s' & -> & hnth0' & Dm0' & D0').
  pose proof (tele_rel_of_sources w w' el hs hs' hr D0 _ _ _ _ eq_refl _ _ _ _ D0' ens0) as [htele hargs].
  (* the right derivation is the cofixpoint rule *)
  assert (hnp' : forall na D C, whred Σ Δ' A_' (tProd na D C) -> False).
  { intros na D C r0.
    pose proof (deep_whnf_unique_det rA' vA0' r0 (dn_whnf_prod Σ Δ' na D C)) as e1. subst A0'.
    destruct (head_rel_right_prod hhA) as (na1 & A1 & B1 & e2). solve_discr. }
  rw inst_mkApps in DW. cbn in DW.
  destruct (deep_normal_cofix_inv DW p' hnp')
    as [(decl1 & nds1 & ns1 & T1 & hnth1 & -> & Dm1 & D1)
       |(pr & md & id & cd & pd & u1 & a1 & ns1 & hdp & _ & rrec)].
  2:{ exfalso.
      pose proof (deep_whnf_unique_det rA' vA0' rrec (dn_whnf_ind Σ Δ' _ _ _)) as e1. subst A0'.
      destruct (deep_type_ind_inv DA) as [nsA ->]. destruct (type_whnf_ind_inv hI) as [nsI ->].
      cbn [normal_form_eqb] in eA. move/andP: eA => [/andP [ei _] _]. apply eqb_eq in ei.
      exact (norec _ _ _ _ _ hdp (eq_sym ei)). }
  pose proof (wX := mfix_wf hm (nth_error_some_nonnil hnth)).
  pose proof (wX' := mfix_wf Dm1 (nth_error_some_nonnil hnth1)).
  rw nth_error_map hnth0' in hnth1. cbn in hnth1. injection hnth1 as <-.
  rw nth_error_map hnth0 in hnth. cbn in hnth. injection hnth as <-.
  pose proof (ens := IHs Δ' _ _ _ ns1 T1 w w' hctx htele whred_refl D1).
  (* the bodies *)
  assert (elm : #|mfix0| = #|mfix0'|).
  { rw -(nf_len_mfix Dm0) -(nf_len_mfix Dm0'). exact (nf_eqb_len _ _ _ enm). }
  pose proof (wXi := wX). pose proof (wXi' := wX').
  rw PCUICInstConv.inst_fix_context_up in wXi. rw PCUICInstConv.inst_fix_context_up in wXi'.
  pose proof (mfix_rel_of_sources w w' el (Θ := fix_context mfix0) (Θ' := fix_context mfix0')
    ltac:(now rw !fix_context_length) hs hs' hr wXi wXi' _ _ Dm0 _ _ Dm0' enm) as hmr.
  rw !fix_context_length -!PCUICInstConv.inst_fix_context_up in hmr.
  pose proof (enm1 := IHm Δ' _ _ nds1 w w' hctx wX wX' (ctx_rel_fix_context hctx wX wX' hmr) hmr Dm1).
  cbn [normal_form_eqb]. rw eqb_refl enm1 ens. reflexivity.
Qed.

(** ** Inductive types *)

Local Ltac ind_head_eq :=
  match goal with e : mkApps (tInd _ _) _ = mkApps (tInd _ _) _ |- _ =>
    destruct (mkApps_eq_inj e eq_refl eq_refl) as [e1 ->]; injection e1 as -> -> end.

(** The derivation of an inductive type, as a type. *)
Lemma deep_type_ind_spine {Γ i u args n s} :
  deep_type Σ Γ (mkApps (tInd i u) args) n s ->
  ∑ mdecl idecl ns s0, declared_inductive Σ i mdecl idecl ×
    (n = nfInd i (normal_instance u) ns) ×
    normal_derivation Σ (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s0)).
Proof using wfΣ.
  intro h. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ _ ?t), v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) (dn_whnf_ind Σ Γ i u args)) as ee;
    subst t end.
  match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  - ind_head_eq. eexists _, _, _, _. split; [eassumption|]. split; [reflexivity|eassumption].
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ (mkApps (tInd _ _) _) _ _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as ee;
      rw head_mkApps in ee; discriminate ee end.
Qed.

(** The derivation of an inductive type, as a relevant term at a type that is
    not a product: the inductive rule, or record eta. *)
Lemma deep_normal_ind_spine {Γ i u args n G nG srt} :
  deep_normal Σ Γ (mkApps (tInd i u) args) n G nG srt -> Sort.is_prop srt = false ->
  (forall na D C, whred Σ Γ G (tProd na D C) -> False) ->
  (∑ mdecl idecl ns s0, declared_inductive Σ i mdecl idecl ×
    (n = nfInd i (normal_instance u) ns) ×
    normal_derivation Σ (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s0))) +
  (∑ p mdecl idecl cdecl pdecl u0 args0, declared_projection Σ p mdecl idecl cdecl pdecl ×
    whred Σ Γ G (mkApps (tInd p.(proj_ind) u0) args0)).
Proof using wfΣ.
  intros h p hnp. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ _ ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) (dn_whnf_ind Σ Γ i u args)) as ee;
    subst t end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  all: try solve [exfalso; match goal with e : mkApps _ _ = mkApps _ _ |- _ =>
    apply (f_equal head) in e; rw !head_mkApps in e; discriminate e end].
  - exfalso. eapply hnp. eassumption.
  - left. ind_head_eq. eexists _, _, _, _. split; [eassumption|]. split; [reflexivity|eassumption].
  - right. eexists _, _, _, _, _, _, _. split; eassumption.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as ee;
      rw head_mkApps in ee; discriminate ee end.
Qed.

(** A weak-head normal type or relevant term whose normal form is the one of
    an inductive type is that inductive, applied. *)
Lemma deep_type_nfInd_spine {Γ t i nu ns s} :
  deep_type Σ Γ t (nfInd i nu ns) s -> whnf Σ Γ t ->
  ∑ u args mdecl idecl s0, (t = mkApps (tInd i u) args) × (nu = normal_instance u) ×
    declared_inductive Σ i mdecl idecl ×
    normal_derivation Σ (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s0)).
Proof using wfΣ.
  intros h hw. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ t ?t'), v : normal_derivation _ (nj_whnf _ ?t') |- _ =>
    pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) hw) as ee; subst t' end.
  match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
  - eexists _, _, _, _, _. split; [reflexivity|]. split; [reflexivity|]. split; eassumption.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ _ (nfInd _ _ _) _ _) |- _ =>
      pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end.
Qed.

Lemma deep_normal_nfInd_spine {Γ t i nu ns G nG srt} :
  deep_normal Σ Γ t (nfInd i nu ns) G nG srt -> Sort.is_prop srt = false -> whnf Σ Γ t ->
  ∑ u args mdecl idecl s0, (t = mkApps (tInd i u) args) × (nu = normal_instance u) ×
    declared_inductive Σ i mdecl idecl ×
    normal_derivation Σ (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s0)).
Proof using wfΣ.
  intros h p hw. unfold deep_normal in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ t ?t'), vt : normal_derivation _ (nj_whnf _ ?t') |- _ =>
    pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) hw) as ee; subst t' end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  - eexists _, _, _, _, _. split; [reflexivity|]. split; [reflexivity|]. split; eassumption.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ _ (nfInd _ _ _) _ _) |- _ =>
      pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end.
Qed.


(** The presentation of an applied inductive type: the right side is the
    same inductive, applied, with an equal instance, and the two telescopes
    are related along the arguments. *)
Lemma ind_presentation {Γ Δ' i u args W' mdecl idecl} :
  wf_local Σ Γ -> wf_local Σ Δ' -> declared_inductive Σ i mdecl idecl ->
  rigid_at (Σ := Σ) Γ (mkApps (tInd i u) args) -> hrel Γ Δ' (mkApps (tInd i u) args) W' ->
  ∑ u' args', (W' = mkApps (tInd i u') args') ×
    (normal_form_eqb Σ (normal_instance u) (normal_instance u') = true) ×
    tele_rel Γ Δ' (idecl.(ind_type)@[u]) (idecl.(ind_type)@[u']) args args' ×
    All2 (clos_rel Σ Γ Δ') args args'.
Proof using wfΣ norm hInj gaps htel hHead hirr.
  intros w w' hdi hrig hh.
  remember (mkApps (tInd i u) args) as W eqn:eW.
  destruct hh as [sa sb esab|naa naa' Aa Aa' Ba Ba' era hcAa hcBa|N N' hN
                 |Ξ Ξ' v0 v0' σ σ' hv hv' hn el hs hs' hr hwv].
  1-2: exfalso; solve_discr.
  1:{ exfalso. destruct (neutral_rel_atom hN) as [ei _].
      rw eW atom_head_mkApps in ei. discriminate ei. }
  assert (ev0 : ∑ args0, (v0 = mkApps (tInd i u) args0) × (args = map (inst σ) args0)).
  { destruct hv as [hd|hne ev].
    - destruct hd as [i0 u0 a0|i0 k0 u0 a0|mf0 id0 a0]; rw inst_mkApps in eW; cbn in eW;
        destruct (mkApps_eq_inj eW eq_refl eq_refl) as [e1 e2]; try discriminate e1.
      injection e1 as -> ->. exists a0. split; [reflexivity|now symmetry].
    - exfalso. pose proof (head_inst_none σ (atom_false_head_var ev)) as eh. rw eW head_mkApps in eh.
      destruct (head v0) eqn:ehd; cbn in eh; try discriminate eh.
      + exact (head_var_none_head (atom_false_head_var ev) _ ehd).
      + pose proof (deep_whne_not_whnf_former hne) as ee. rw ehd in ee. discriminate ee. }
  destruct ev0 as (args0 & -> & ->). clear eW.
  assert (hwv0' : whnf Σ Ξ' v0').
  { destruct hv' as [hd'|hne' _];
      [destruct hd'; [apply dn_whnf_ind|apply dn_whnf_construct|apply dn_whnf_cofix]
      |now apply dn_whnf_ne]. }
  (* the two source spines *)
  assert (hsp : ∑ u' args0' ns0 ns0' s0 s0',
    (v0' = mkApps (tInd i u') args0') ×
    (normal_form_eqb Σ (normal_instance u) (normal_instance u') = true) ×
    (normal_form_eqb Σ ns0 ns0' = true) ×
    normal_derivation Σ (nj_spine Ξ (idecl.(ind_type)@[u]) args0 ns0 (tSort s0)) ×
    normal_derivation Σ (nj_spine Ξ' (idecl.(ind_type)@[u']) args0' ns0' (tSort s0'))).
  { destruct hn as [G G' n0 n0' nG nG' srt0 srt0' p0 p0' h0 h0' e0 eG0|n0 n0' srt0 srt0' h0 h0' e0].
    - assert (hnpG : forall na D C, whred Σ Ξ G (tProd na D C) -> False).
      { intros na D C rG. pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. cbn in rGi.
        exact (rigid_not_product hInj gaps htel hrig
          (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h0).2) rGi). }
      destruct (deep_normal_ind_spine h0 p0 hnpG)
        as [(md0 & id0 & ns0 & s0 & hd0 & -> & D0)
           |(pr & md & id & cd & pd & u1 & a1 & hdp & rGrec)].
      2:{ exfalso. pose proof (whred_inst w hs (hirr _ _ _ w hs) rGrec) as rGi.
          rw inst_mkApps in rGi. cbn in rGi. destruct (record_has_projs hdp) as [hi hne].
          apply hne. exact (rigid_not_record hInj gaps htel hrig
            (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h0).2) rGi hi). }
      destruct (declared_inductive_uniq hdi hd0) as [<- <-].
      destruct n0'; try discriminate e0. cbn [normal_form_eqb] in e0.
      move/andP: e0 => [/andP [ei eu] ens0]. apply eqb_eq in ei. subst.
      destruct (deep_normal_nfInd_spine h0' p0' hwv0')
        as (u' & args0' & md' & id' & s0' & -> & -> & hd' & D0').
      destruct (declared_inductive_uniq hdi hd') as [<- <-].
      eexists _, _, _, _, _, _. split; [reflexivity|]. split; [exact eu|]. split; [exact ens0|].
      split; eassumption.
    - destruct (deep_type_ind_spine h0) as (md0 & id0 & ns0 & s0 & hd0 & -> & D0).
      destruct (declared_inductive_uniq hdi hd0) as [<- <-].
      destruct n0'; try discriminate e0. cbn [normal_form_eqb] in e0.
      move/andP: e0 => [/andP [ei eu] ens0]. apply eqb_eq in ei. subst.
      destruct (deep_type_nfInd_spine h0' hwv0')
        as (u' & args0' & md' & id' & s0' & -> & -> & hd' & D0').
      destruct (declared_inductive_uniq hdi hd') as [<- <-].
      eexists _, _, _, _, _, _. split; [reflexivity|]. split; [exact eu|]. split; [exact ens0|].
      split; eassumption. }
  destruct hsp as (u' & args0' & ns0 & ns0' & s0 & s0' & -> & eu & ens0 & D0 & D0').
  exists u', (map (inst σ') args0'). split; [now rw inst_mkApps|]. split; [exact eu|].
  pose proof (tele_rel_of_sources w w' el hs hs' hr D0 _ _ _ _ eq_refl _ _ _ _ D0' ens0) as [htele hargs].
  pose proof (PCUICClosedTyp.declared_inductive_closed_type Σ mdecl i idecl wfΣ hdi) as cl.
  rw !PCUICInstConv.inst_closed0 in htele;
    [now rw PCUICClosed.closedn_subst_instance|now rw PCUICClosed.closedn_subst_instance|].
  exact (htele, hargs).
Qed.

(** Types: an inductive type. *)
Lemma K_type_ind {Γ i u args mdecl idecl s S ns} :
  declared_inductive Σ i mdecl idecl -> typing Σ Γ (mkApps (tInd i u) args) (tSort S) ->
  K_prop (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s)) ->
  K_prop (nj_type_whnf Γ (mkApps (tInd i u) args) (nfInd i (normal_instance u) ns) S).
Proof using wfΣ norm hInj gaps htel hHead hirr.
  intros hdi hW IHs Δ' W' n' s' w w' hctx hh D'.
  pose proof (hW' := deep_type_typing _ _ _ _ _ D').
  destruct (ind_presentation w w' hdi (type_sim_hyp hW hW').1 hh) as (u' & args' & -> & eu & htele & _).
  destruct (deep_type_ind_spine D') as (md' & id' & ns' & s0' & hd' & -> & D1).
  destruct (declared_inductive_uniq hdi hd') as [<- <-].
  pose proof (IHs Δ' _ _ args' ns' _ w w' hctx htele whred_refl D1) as ens.
  split.
  - cbn [normal_form_eqb]. now rw eqb_refl eu ens.
  - unfold same_prop. now rw (ind_sort_prop hInj gaps hdi hW) (ind_sort_prop hInj gaps hdi hW').
Qed.

(** Terms: an inductive type. *)
Lemma K_normal_ind {Γ i u args mdecl idecl s S U ns} :
  declared_inductive Σ i mdecl idecl ->
  K_prop (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
  K_prop (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s)) ->
  K_whnf_prop Γ (mkApps (tInd i u) args) (nfInd i (normal_instance u) ns) (tSort S) (nfSort S) U.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros hdi IH IHs Δ' T_ T_' A_ A_' n' nA' s' w w' hctx hc rT vW hT hA_ rA vA cA hcA p D'.
  assert (hnpS : forall na0 D0 C0, tSort S <> tProd na0 D0 C0) by (intros; discriminate).
  assert (hnrS : not_record Σ (tSort S)) by (intros i0 u0 a0 md id e0 _; solve_discr).
  pose proof (hrigW := (term_sim_hyp (whred_typing gaps hHead hT rT) hA_ p rA vA hnpS hnrS
    (deep_normal_typing _ _ _ _ _ _ D').2).1).
  destruct (whnf_prelude w w' hctx hc rT vW hT hA_ rA vA hcA p D' hnpS hnrS)
    as (W' & A0' & hh & hhA & vW' & vA0' & rA' & DW & DA).
  destruct (IH Δ' A0' nA' s' w w' hctx hhA DA) as [eA es].
  pose proof (is_prop_eqb es p) as p'. split; [|exact eA].
  destruct (ind_presentation w w' hdi hrigW hh) as (u' & args' & -> & eu & htele & _).
  assert (hnp' : forall na D C, whred Σ Δ' A_' (tProd na D C) -> False).
  { intros na D C r0.
    pose proof (deep_whnf_unique_det rA' vA0' r0 (dn_whnf_prod Σ Δ' na D C)) as e1. subst A0'.
    destruct (head_rel_right_prod hhA) as (na1 & A1 & B1 & e2). discriminate e2. }
  destruct (deep_normal_ind_spine DW p' hnp')
    as [(md' & id' & ns' & s0' & hd' & -> & D1)|(pr & md & id & cd & pd & u1 & a1 & hdp & rrec)].
  2:{ exfalso.
      pose proof (deep_whnf_unique_det rA' vA0' rrec (dn_whnf_ind Σ Δ' _ _ _)) as e1. subst A0'.
      destruct (head_rel_sort_inv hhA) as (sb & e2 & _). solve_discr. }
  destruct (declared_inductive_uniq hdi hd') as [<- <-].
  pose proof (IHs Δ' _ _ args' ns' _ w w' hctx htele whred_refl D1) as ens.
  cbn [normal_form_eqb]. now rw eqb_refl eu ens.
Qed.

(** ** Projections of neutrals *)

(** Related neutrals, both typed, are related closures. *)
Lemma neutral_rel_clos {Δ Δ' N N' T T'} :
  wf_local Σ Δ -> wf_local Σ Δ' -> nrel Δ Δ' N N' ->
  typing Σ Δ N T -> typing Σ Δ' N' T' -> clos_rel Σ Δ Δ' N N'.
Proof using wfΣ norm.
  intros w w' h. revert T T'.
  induction h as [i|c u u' decl hd hbody eu|c u u' decl a a' hd hbody eu pr ha|f f' a a' hf IH hnc ha
                 |p c c' hc IH]; intros T T' ht ht'.
  - apply cr_rel.
  - destruct (inversion_Const_consistent ht) as (d1 & hd1 & cu).
    destruct (inversion_Const_consistent ht') as (d2 & hd2 & cu').
    pose proof (declared_constant_uniq hd hd1) as <-. pose proof (declared_constant_uniq hd hd2) as <-.
    exact (const_clos w w' hd cu cu' eu).
  - destruct (PCUICValueShape.inversion_App ht) as (na & A & B & hf & _ & _).
    destruct (PCUICValueShape.inversion_App ht') as (na' & A' & B' & hf' & _ & _).
    destruct (inversion_Const_consistent hf) as (d1 & hd1 & cu).
    destruct (inversion_Const_consistent hf') as (d2 & hd2 & cu').
    pose proof (declared_constant_uniq hd hd1) as <-. pose proof (declared_constant_uniq hd hd2) as <-.
    exact (cr_app _ _ _ _ _ _ _ (const_clos w w' hd cu cu' eu) ha).
  - destruct (PCUICValueShape.inversion_App ht) as (na & A & B & hf0 & _ & _).
    destruct (PCUICValueShape.inversion_App ht') as (na' & A' & B' & hf0' & _ & _).
    exact (cr_app _ _ _ _ _ _ _ (IH _ _ hf0 hf0') ha).
  - destruct (PCUICIotaTyping.inversion_Proj ht) as (u & md & id & cd & pd & args & _ & hc0 & _).
    destruct (PCUICIotaTyping.inversion_Proj ht') as (u' & md' & id' & cd' & pd' & args' & _ & hc0' & _).
    exact (cr_proj _ _ _ _ _ _ (IH _ _ hc0 hc0')).
Qed.


Lemma clos_sub_consn {Δ Δ' s s' σ σ'} :
  All2 (clos_rel Σ Δ Δ') s s' -> clos_sub Σ Δ Δ' σ σ' -> clos_sub Σ Δ Δ' (s ⋅n σ) (s' ⋅n σ').
Proof using Type.
  intros h hs.
  induction h as [|a a' l l' ha h IH]; intro x.
  - rw !subst_consn_nil. apply hs.
  - rw !subst_consn_subst_cons. exact (clos_sub_cons ha IH x).
Qed.

(** A typed substitution restricts to the top of its source context. *)
Lemma well_subst_app_inv {Γ Ξ σ Δ} : Σ ;;; Δ ⊢ σ : (Γ ,,, Ξ) -> Σ ;;; Δ ⊢ σ : Ξ.
Proof using Type.
  intros [ht hu]. split.
  - intros x decl e. apply ht. unfold app_context. rw nth_error_app_lt; [exact (nth_error_Some_length e)|exact e].
  - intros x decl e. apply hu. unfold app_context. rw nth_error_app_lt; [exact (nth_error_Some_length e)|exact e].
Qed.

(** The instances of the projection context, and of the field type in it. *)
Lemma proj_field_typing {p mdecl idecl cdecl pdecl u} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  ∑ s, typing Σ (projection_context p.(proj_ind) mdecl idecl u) (pdecl.(proj_type)@[u]) (tSort s).
Proof using wfΣ.
  intros hd cu.
  destruct (@projection_type_valid cf Σ wfΣ p mdecl idecl cdecl pdecl hd) as (_ & s & hs & _).
  cbn in hs.
  eapply (typing_subst_instance_decl Σ _ _ _ (inductive_mind p.(proj_ind))
            (InductiveDecl mdecl) u) in hs; tea.
  2: exact (declared_projection_lookup hd).
  rw (subst_instance_projection_context_gen cu) in hs.
  eexists. exact hs.
Qed.

(** The substitution of the projection context by a scrutinee and its
    parameters is typed. *)
Lemma proj_subst_typed {Γ p mdecl idecl cdecl pdecl u c args} :
  wf_local Σ Γ -> declared_projection Σ p mdecl idecl cdecl pdecl ->
  typing Σ Γ c (mkApps (tInd p.(proj_ind) u) args) -> #|args| = mdecl.(ind_npars) ->
  consistent_instance_ext Σ (ind_universes mdecl) u ×
  subslet Σ Γ (c :: List.rev args) (projection_context p.(proj_ind) mdecl idecl u) ×
  Σ ;;; Γ ⊢ ((c :: List.rev args) ⋅n ids) : projection_context p.(proj_ind) mdecl idecl u.
Proof using wfΣ norm.
  intros w hd hc hlen.
  destruct (@deep_ind_params_subslet cf Σ wfΣ norm Γ _ mdecl idecl u c args (proj1 (proj1 hd)) hc hlen)
    as [cu subsp].
  pose proof (subs := projection_subslet (proj1 (proj1 hd)) hc hlen subsp).
  split; [exact cu|]. split; [exact subs|].
  pose proof (subslet_well_subst (Δ := []) subs w) as hw.
  exact (well_subst_app_inv (Γ := Γ) (PCUICInstConv.well_subst_ext _ _ _ _ _ hw (Upn_0 _))).
Qed.

Lemma ueq_mkApps_ind_inv {i i' u u' l l'} :
  ueq (global_ext_constraints Σ) (mkApps (tInd i u) l) (mkApps (tInd i' u') l') ->
  (i = i') × cmp_universe_instance (eq_universe (global_ext_constraints Σ)) u u' ×
  All2 (ueq (global_ext_constraints Σ)) l l'.
Proof using Type.
  intro h. destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ h) as (h0 & l0 & (hh & hl) & e).
  depelim hh.
  destruct (mkApps_eq_inj e eq_refl eq_refl) as [e1 ->]. injection e1 as -> ->.
  split; [reflexivity|]. split; assumption.
Qed.

(** The right derivation of a projection. *)
Lemma neutral_proj_right {j} (h : normal_derivation Σ j) :
  forall Γ p c n T s, j = nj_neutral Γ (tProj p c) n T s ->
  ∑ u args mdecl idecl cdecl pdecl nr nc sr,
    declared_projection Σ p mdecl idecl cdecl pdecl × (#|args| = mdecl.(ind_npars)) ×
    (n = nfProj p nr nc) ×
    normal_derivation Σ (nj_type Γ (mkApps (tInd p.(proj_ind) u) args) nr sr) ×
    normal_derivation Σ (nj_neutral Γ c nc (mkApps (tInd p.(proj_ind) u) args) sr) ×
    whred Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) T.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: try solve [solve_discr].
  - eexists _, _, _, _, _, _, _, _, _. split; [eassumption|]. split; [eassumption|].
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. apply whred_refl.
  - match goal with IH : forall Γ p c n T s, nj_neutral _ _ _ _ _ = _ -> _ |- _ =>
      destruct (IH _ _ _ _ _ _ eq_refl)
        as (u & args & md & id & cd & pd & nr & nc & sr & hd & hl & -> & hR & hc & r) end.
    exists u, args, md, id, cd, pd, nr, nc, sr.
    split; [exact hd|]. split; [exact hl|]. split; [reflexivity|]. split; [exact hR|]. split; [exact hc|].
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    eapply whred_trans; eassumption.
Qed.

(** Neutrals: a projection. The inferred record types are linked, so the
    right one reduces to the same inductive at an equal instance, with
    related parameters; the field types are then instances of related
    sources, the declared field type at the two instances. *)
Lemma K_neutral_proj {Γ p c u args mdecl idecl cdecl pdecl sr sf nr nc} :
  declared_projection Σ p mdecl idecl cdecl pdecl -> #|args| = mdecl.(ind_npars) ->
  normal_derivation Σ (nj_type Γ (mkApps (tInd p.(proj_ind) u) args) nr sr) ->
  normal_derivation Σ (nj_neutral Γ c nc (mkApps (tInd p.(proj_ind) u) args) sr) ->
  K_prop (nj_type Γ (mkApps (tInd p.(proj_ind) u) args) nr sr) ->
  K_prop (nj_neutral Γ c nc (mkApps (tInd p.(proj_ind) u) args) sr) ->
  K_prop (nj_neutral Γ (tProj p c) (nfProj p nr nc)
    (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) sf).
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros hd hlen hR hc IHR IHc Δ' N' n' A' s' w w' hctx hN D'.
  assert (hN0 : ∑ c', (N' = tProj p c') × nrel Γ Δ' c c')
    by (inversion hN; subst; eexists; split; [reflexivity|eassumption]).
  destruct hN0 as (c' & -> & hrc).
  destruct (neutral_proj_right D' _ _ _ _ _ _ eq_refl)
    as (u' & args' & md' & id' & cd' & pd' & nr' & nc' & sr' & hd' & hlen' & -> & hR' & hc' & rT').
  destruct (declared_projection_uniq hd hd') as (<- & <- & <- & <-).
  destruct (IHc Δ' c' nc' _ sr' w w' hctx hrc hc') as [ec (R'' & S'' & hcR & hag & hR''t)].
  pose proof (hRt := deep_type_typing _ _ _ _ _ hR).
  pose proof (hRt' := deep_type_typing _ _ _ _ _ hR').
  pose proof (hrig := type_sim_hyp hRt hR''t).
  destruct (present_red hInj gaps htel hHead hirr hob hCtorLF w w' hctx hcR hrig whred_refl
    (dn_whnf_ind Σ Γ _ _ _)) as (W' & rW & hh).
  destruct (ind_presentation w w' (proj1 (proj1 hd)) hrig.1 hh) as (u'' & args'' & -> & eu & htele & hpargs).
  pose proof (hag _ _ rW (dn_whnf_ind Σ Δ' _ _ _) whred_refl (dn_whnf_ind Σ Δ' _ _ _)) as eW.
  destruct (ueq_mkApps_ind_inv eW) as (_ & cu''u' & hargs).
  pose proof (hWt := whred_typing gaps hHead hR''t rW).
  (* the record types have equal normal forms *)
  destruct (deep_type_normalization_in Δ' R'' S'' hR''t) as [nR'' DR''].
  destruct (IHR Δ' _ R'' nR'' S'' w w' hctx hcR whred_refl hRt DR'') as [er1 _].
  pose proof (DW := deep_type_reduct gaps hWt rW DR'').
  destruct (deep_type_ueq (uctx_refl _ Δ') eW DW hR') as [er2 _].
  pose proof (er := normal_form_eqb_trans _ _ _ _ er1 er2).
  split; [cbn [normal_form_eqb]; now rw eqb_refl er ec|].
  (* the scrutinees and their substitutions *)
  pose proof (hct := deep_neutral_typing _ _ _ _ _ hc).
  pose proof (hct' := deep_neutral_typing _ _ _ _ _ hc').
  pose proof (hct'' := retype_ueq gaps htel hCtorLF hct' hRt' hWt (ueq_sym _ eW)).
  assert (hlen'' : #|args''| = mdecl.(ind_npars)) by (rw (All2_length hargs); exact hlen').
  destruct (proj_subst_typed w hd hct hlen) as (cu & subs & hs).
  destruct (proj_subst_typed w' hd hct'' hlen'') as (cu'' & subs'' & hs'').
  pose proof (hcc := neutral_rel_clos w w' hrc hct hct').
  (* the two sources *)
  pose proof (hcmp := normal_instance_cmp eu).
  assert (hux : uctx (global_ext_constraints Σ) (projection_context p.(proj_ind) mdecl idecl u)
    (projection_context p.(proj_ind) mdecl idecl u'')).
  { rw -(subst_instance_projection_context_gen cu) -(subst_instance_projection_context_gen cu'').
    exact (uctx_subst_instance _ _ hcmp). }
  destruct (proj_field_typing hd cu) as [sF hF].
  destruct (proj_field_typing hd cu'') as [sF'' hF''].
  destruct (deep_type_normalization_in _ _ _ hF) as [nF DF].
  destruct (deep_type_normalization_in _ _ _ hF'') as [nF'' DF''].
  destruct (deep_type_ueq hux (ueq_subst_instance _ _ hcmp) DF DF'') as [eF _].
  (* the right field type *)
  pose proof (hF''s := substitution (Δ := []) subs'' (weaken_ctx Δ' w' hF'')). cbn in hF''s.
  exists (subst0 (c' :: List.rev args'') pdecl.(proj_type)@[u'']), sF''.
  split; [|split].
  - rw !subst0_inst.
    refine (cr_clos Σ Γ Δ' _ _ _ _ _ _ (uctx_length _ hux) (nfr_type Σ _ _ _ _ _ _ _ _ DF DF'' eF) hs hs'' _).
    apply clos_sub_consn; [|exact (clos_sub_ids Σ Γ Δ')].
    constructor; [exact hcc|]. apply All2_rev. exact hpargs.
  - apply (wagree_red_r rT').
    apply (wagree_of_ueq hF''s).
    apply ueq_subst; [constructor; [apply ueq_refl|apply All2_rev; exact hargs]|].
    exact (ueq_subst_instance _ _ cu''u').
  - exact hF''s.
Qed.

(** ** Records *)

Lemma whred_proj {Γ c c'} p : whred Σ Γ c c' -> whred Σ Γ (tProj p c) (tProj p c').
Proof using Type.
  unfold whred. intro h. remember (nj_red Γ c c') as j eqn:ej. revert c c' ej.
  induction h; intros c0 c0' ej; noconf ej.
  - apply dn_red_refl.
  - eapply dn_red_step; [exact (dn_proj_c Σ Γ p _ _ h1)|exact (IHh2 _ _ eq_refl)].
Qed.

Lemma red_typed_of_whred {Γ t u A} : typing Σ Γ t A -> whred Σ Γ t u ->
  PCUICAlgoConv.red_typed Σ Γ A t u.
Proof using wfΣ gaps hHead.
  intros ht r. unfold whred in r. remember (nj_red Γ t u) as j eqn:ej.
  revert t u ej ht. induction r; intros ? ? ej ht; noconf ej; [now apply PCUICAlgoConv.hred_refl|].
  match goal with st : normal_derivation _ (nj_step _ _ _),
    IH : forall t u, nj_red _ _ _ = nj_red _ t u -> _ |- _ =>
    exact (PCUICAlgoConv.hred_step _ _ _ _ _ _ ht st (IH _ _ eq_refl (whred1_typing gaps hHead ht st))) end.
Qed.

Lemma subst0_cons_split x l P : subst0 (x :: l) P = (subst l 1 P) {0 := x}.
Proof using Type.
  change (x :: l) with ([x] ++ l). rw subst_app_simpl. reflexivity.
Qed.

Lemma inst_up1_subst1 B σ a : (B.[up 1 σ]) {0 := a} = B.[a ⋅ σ].
Proof using Type.
  rw subst1_inst_ids. replace (B.[up 1 σ]) with B.[⇑ σ] by (apply inst_ext; symmetry; apply up_Up).
  sigma. apply inst_ext. intros [|i]; [reflexivity|]. cbn. unfold subst_compose. sigma. reflexivity.
Qed.

Lemma ueq_prod_inv {na A B T'} : ueq (global_ext_constraints Σ) (tProd na A B) T' ->
  ∑ na' A' B', (T' = tProd na' A' B') × eq_binder_annot na na' ×
    ueq (global_ext_constraints Σ) A A' × ueq (global_ext_constraints Σ) B B'.
Proof using Type.
  intro h. unfold ueq in h. depelim h. eexists _, _, _. split; [reflexivity|].
  split; [assumption|]. split; assumption.
Qed.

(** A projection of an unreduced record is typed at the field type of its
    reduct: the two instances of the field type are convertible. *)
Lemma proj_retype {Γ p mdecl idecl cdecl pdecl u args T t} :
  declared_projection Σ p mdecl idecl cdecl pdecl -> #|args| = mdecl.(ind_npars) ->
  typing Σ Γ T (mkApps (tInd p.(proj_ind) u) args) -> whred Σ Γ T t ->
  typing Σ Γ (tProj p T) (subst0 (t :: List.rev args) pdecl.(proj_type)@[u]).
Proof using wfΣ norm gaps hHead.
  intros hd hlen hT r.
  destruct (@proj_type_under_record_binder cf Σ wfΣ (@projection_type_valid cf Σ wfΣ)
    (@deep_ind_params_subslet cf Σ wfΣ norm) Γ p T u mdecl idecl cdecl pdecl args hd hT hlen)
    as [sB hB].
  pose proof (ht := whred_typing gaps hHead hT r).
  pose proof (hBT := substitution0 hB hT). cbn in hBT.
  pose proof (hBt := substitution0 hB ht). cbn in hBt.
  assert (hproj : typing Σ Γ (tProj p T) (subst0 (T :: List.rev args) pdecl.(proj_type)@[u])).
  { eapply type_Proj; [exact hd|exact hT|exact hlen|]. rw subst0_cons_split. exact hBT. }
  rw subst0_cons_split in hproj. rw subst0_cons_split.
  pose proof (conv := PCUICSubstCongr.conv_subst0 hB hT ht
    (PCUICAlgoConvSound.red_spec hHead _ _ _ _ (red_typed_of_whred hT r))).
  exact (type_Cumul _ _ _ _ _ _ hproj hBt conv).
Qed.

(** Two product telescopes that are instances of types equal up to
    universes, along arguments that are related by a given relation, are
    related. *)
Lemma tele_rel_walk {Δ Δ'} (w : wf_local Σ Δ) (w' : wf_local Σ Δ') :
  forall l l' tys tys' Ξ Ξ' G G' sG sG' σ σ' T T' U U',
  G.[σ] = T -> G'.[σ'] = T' ->
  #|l| = #|l'| -> rigid_pi_telescope G = true ->
  uctx (global_ext_constraints Σ) Ξ Ξ' -> ueq (global_ext_constraints Σ) G G' ->
  typing Σ Ξ G (tSort sG) -> typing Σ Ξ' G' (tSort sG') ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  PCUICRecordEta.prod_telescope (Σ := Σ) Δ T l tys U ->
  All2 (fun a A => (∑ s, typing Σ Δ A (tSort s)) -> typing Σ Δ a A) l tys ->
  PCUICRecordEta.prod_telescope (Σ := Σ) Δ' T' l' tys' U' ->
  All2 (fun a A => (∑ s, typing Σ Δ' A (tSort s)) -> typing Σ Δ' a A) l' tys' ->
  (forall k a a' A A', nth_error l k = Some a -> nth_error l' k = Some a' ->
    nth_error tys k = Some A -> nth_error tys' k = Some A' -> arg_rel Δ Δ' A A' a a') ->
  tele_rel Δ Δ' T T' l l'.
Proof using wfΣ norm.
  induction l as [|a l IH]; intros l' tys tys' Ξ Ξ' G G' sG sG' σ σ' T T' U U' eT eT' el hrig hu hG
    hGt hGt' hs hs' hr pt ht pt' ht' harg.
  - destruct l'; [constructor|discriminate el].
  - destruct l' as [|a' l'']; [discriminate el|]. injection el as el.
    destruct G; cbn in hrig; try discriminate hrig;
      try solve [subst T; cbn in pt; inversion pt].
    rename na into na0, G1 into A0, G2 into B0.
    destruct (ueq_prod_inv hG) as (na' & A0' & B0' & -> & hna & hA0 & hB0).
    subst T T'. cbn in pt, pt'. depelim pt. depelim pt'. depelim ht. depelim ht'.
    destruct (inversion_Prod_principal hGt) as (sa & sb & hA0t & hB0t & _).
    destruct (inversion_Prod_principal hGt') as (sa' & sb' & hA0t' & hB0t' & _).
    match goal with h1 : (∑ s, typing Σ Δ A0.[σ] (tSort s)) -> typing Σ Δ a A0.[σ] |- _ =>
      pose proof (ha := h1 (sa; type_inst w hs hA0t)) end.
    match goal with h1 : (∑ s, typing Σ Δ' A0'.[σ'] (tSort s)) -> typing Σ Δ' a' A0'.[σ'] |- _ =>
      pose proof (ha' := h1 (sa'; type_inst w' hs' hA0t')) end.
    pose proof (wext := wf_local_vass_inst w hs (typing_wf_local hB0t)).
    pose proof (wext' := wf_local_vass_inst w' hs' (typing_wf_local hB0t')).
    destruct (deep_type_normalization_in _ _ _ hA0t) as [nA DA].
    destruct (deep_type_normalization_in _ _ _ hA0t') as [nA' DA'].
    destruct (deep_type_ueq hu hA0 DA DA') as [eA _].
    assert (hu1 : uctx (global_ext_constraints Σ) (Ξ ,, vass na0 A0) (Ξ' ,, vass na' A0'))
      by (constructor; [exact (hna, (tt, hA0))|exact hu]).
    destruct (deep_type_normalization_in _ _ _ hB0t) as [nB DB].
    destruct (deep_type_normalization_in _ _ _ hB0t') as [nB' DB'].
    destruct (deep_type_ueq hu1 hB0 DB DB') as [eB _].
    eapply (tr_cons Δ Δ' _ _ na0 na' A0.[σ] A0'.[σ'] B0.[up 1 σ] B0'.[up 1 σ']).
    + apply whred_refl.
    + apply whred_refl.
    + exact hna.
    + exact (cr_clos Σ Δ Δ' Ξ Ξ' A0 A0' σ σ' (uctx_length _ hu)
        (nfr_type Σ _ _ _ _ _ _ _ _ DA DA' eA) hs hs' hr).
    + replace B0.[up 1 σ] with B0.[⇑ σ] by (apply inst_ext; symmetry; apply up_Up).
      replace B0'.[up 1 σ'] with B0'.[⇑ σ'] by (apply inst_ext; symmetry; apply up_Up).
      refine (cr_clos Σ _ _ (Ξ ,, vass na0 A0) (Ξ' ,, vass na' A0') B0 B0' (⇑ σ) (⇑ σ') _
        (nfr_type Σ _ _ _ _ _ _ _ _ DB DB' eB)
        (well_subst_Up wext hs) (well_subst_Up wext' hs') (clos_sub_up wext wext' hr)).
      cbn. now rw (uctx_length _ hu).
    + exact (harg 0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl).
    + intros hca.
      exact (IH l'' _ _ _ _ B0 B0' sb sb' (a ⋅ σ) (a' ⋅ σ') _ _ _ _
        (eq_sym (inst_up1_subst1 _ _ _)) (eq_sym (inst_up1_subst1 _ _ _)) el hrig hu1 hB0 hB0t hB0t'
        (well_subst_cons hs ha) (well_subst_cons hs' ha')
        (clos_sub_cons hca hr) pt ht pt' ht' (fun k => harg (S k))).
Qed.

(** The right derivation of a term at a record type is the record rule. *)
Lemma deep_normal_record_right {Γ T n A nA s p mdecl idecl cdecl pdecl u args} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  deep_normal Σ Γ T n A nA s -> Sort.is_prop s = false ->
  whred Σ Γ A (mkApps (tInd p.(proj_ind) u) args) ->
  ∑ W ns, whred Σ Γ T W × (n = nfConstruct p.(proj_ind) 0 (normal_instance u) ns) ×
    normal_derivation Σ (nj_spine Γ (type_of_constructor mdecl cdecl (p.(proj_ind), 0) u)
      (args ++ mapi (fun k _ => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k) W)
        idecl.(ind_projs)) ns (mkApps (tInd p.(proj_ind) u) args)).
Proof using wfΣ.
  intros hd h ps rA. destruct (record_has_projs hd) as [hi hne].
  unfold deep_normal in h. inversion h; subst; [discriminate ps|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with rA1 : normal_derivation _ (nj_red _ A ?A1), vA1 : normal_derivation _ (nj_whnf _ ?A1) |- _ =>
    pose proof (deep_whnf_unique_det rA1 vA1 rA (dn_whnf_ind Σ Γ _ _ _)) as ee; subst A1 end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  all: first
    [ solve [exfalso; apply hne;
        match goal with dc : declared_constructor _ (?i2, _) _ ?id2 _, hp : ind_projs ?id2 = [],
          e : mkApps (tInd ?i2 _) _ = mkApps (tInd _ _) _ |- _ =>
          destruct (mkApps_eq_inj e eq_refl eq_refl) as [e1 _]; injection e1 as e3 _;
          rw e3 in dc; destruct (declared_inductive_uniq hi (proj1 dc)) as [_ <-]; exact hp end]
    | solve [exfalso; apply hne;
        match goal with dc : declared_inductive _ ?i2 _ ?id2, hp : ind_projs ?id2 = [],
          e : mkApps (tInd ?i2 _) _ = mkApps (tInd _ _) _ |- _ =>
          destruct (mkApps_eq_inj e eq_refl eq_refl) as [e1 _]; injection e1 as e3 _;
          rw e3 in dc; destruct (declared_inductive_uniq hi dc) as [_ <-]; exact hp end]
    | solve [exfalso; apply hne;
        match goal with hN : forall i u args mdecl idecl, _ = mkApps (tInd i u) args -> _ -> _ |- _ =>
          exact (hN _ _ _ _ _ eq_refl hi) end]
    | idtac ].
  match goal with d2 : declared_projection _ ?p2 _ _ _ _,
    e : mkApps (tInd (proj_ind ?p2) _) _ = mkApps (tInd _ _) _ |- _ =>
    destruct (mkApps_eq_inj e eq_refl eq_refl) as [e1 e2]; injection e1 as e3 e4;
    pose proof (dc2 := proj1 d2); rw e3 in dc2;
    destruct (declared_constructor_uniq (proj1 hd) dc2) as [<- [<- <-]] end.
  subst. eexists _, _. split; [eassumption|]. rw -e3. split; [reflexivity|eassumption].
Qed.

(** Terms at a record type. Both sides are eta-expanded along the same
    record: the parameters are related by the presentation of the two types,
    and the fields are projections of the reducts of related terms. *)
Lemma K_normal_record {Γ t p mdecl idecl cdecl pdecl u args ns nI s} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  normal_derivation Σ (nj_spine Γ (type_of_constructor mdecl cdecl (p.(proj_ind), 0) u)
    (args ++ mapi (fun k _ => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k) t) idecl.(ind_projs))
    ns (mkApps (tInd p.(proj_ind) u) args)) ->
  K_prop (nj_type_whnf Γ (mkApps (tInd p.(proj_ind) u) args) nI s) ->
  K_prop (nj_spine Γ (type_of_constructor mdecl cdecl (p.(proj_ind), 0) u)
    (args ++ mapi (fun k _ => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k) t) idecl.(ind_projs))
    ns (mkApps (tInd p.(proj_ind) u) args)) ->
  K_whnf_prop Γ t (nfConstruct p.(proj_ind) 0 (normal_instance u) ns)
    (mkApps (tInd p.(proj_ind) u) args) nI s.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob.
  intros hd hsp IHI IHs Δ' T T' A A' n' nA' s' w w' hctx hc rT vt hT hA rA vA cA hcA p0 D'.
  destruct (deep_normal_typing _ _ _ _ _ _ D') as [hA' hT'].
  destruct (present_red hInj gaps htel hHead hirr hob hCtorLF w w' hctx hcA (type_sim_hyp hA hA') rA vA)
    as (A0' & rA' & hhA).
  pose proof (hA0't := whred_typing gaps hHead hA' rA').
  pose proof (DA := deep_type_reduct gaps hA0't rA' (deep_normal_boundary _ _ _ _ _ _ _ D')).
  destruct (IHI Δ' A0' nA' s' w w' hctx hhA DA) as [eA es].
  pose proof (p' := is_prop_eqb es p0).
  pose proof (hRt := whred_typing gaps hHead hA rA).
  destruct (ind_presentation w w' (proj1 (proj1 hd)) (type_sim_hyp hRt hA0't).1 hhA)
    as (u' & args' & -> & eu & _ & hpargs).
  destruct (deep_normal_record_right hd D' p' rA') as (W' & ns' & rT' & -> & hsp').
  split; [|exact eA].
  (* the two terms at their record types *)
  pose proof (hRT := type_Cumul _ _ _ _ _ _ hT hRt cA).
  pose proof (hcA' := PCUICAlgoConvSound.red_spec hHead _ _ _ _ (red_typed_of_whred hA' rA')).
  pose proof (hRT' := type_Cumul _ _ _ _ _ _ hT' hA0't hcA').
  pose proof (htR := whred_typing gaps hHead hRT rT).
  pose proof (hWR' := whred_typing gaps hHead hRT' rT').
  pose proof (hlen := record_npars (wfΣ := wfΣ) htel hCtorLF hd (mapi_length _ _) hsp
    (fun _ _ _ => PCUICAlgoConvInversion.mkApps_ind_not_prod)).
  pose proof (hlen' := record_npars (wfΣ := wfΣ) htel hCtorLF hd (mapi_length _ _) hsp'
    (fun _ _ _ => PCUICAlgoConvInversion.mkApps_ind_not_prod)).
  (* the telescopes of the constructor *)
  pose proof (hParams := deep_ctor_param_telescope (wfΣ := wfΣ) (norm := norm)
    (ind_params_let_free_of_telescope htel)).
  pose proof (hProjs := deep_record_proj_telescope (wfΣ := wfΣ) (norm := norm) htel hCtorLF).
  destruct (hParams Γ p mdecl idecl cdecl pdecl u args t hd hlen htR) as (ptys & T1 & hpar & hpty).
  pose proof (hfl := hProjs Γ p mdecl idecl cdecl pdecl u args t ptys T1 hd hlen htR hpar).
  destruct (hParams Δ' p mdecl idecl cdecl pdecl u' args' W' hd hlen' hWR') as (ptys' & T1' & hpar' & hpty').
  pose proof (hfl' := hProjs Δ' p mdecl idecl cdecl pdecl u' args' W' ptys' T1' hd hlen' hWR' hpar').
  assert (hall : All2 (fun a A => (∑ s, typing Σ Γ A (tSort s)) -> typing Σ Γ a A)
    (args ++ mapi (fun k _ => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k) t) idecl.(ind_projs))
    (ptys ++ mapi (fun i pd => subst0 (t :: List.rev args) pd.(proj_type)@[u]) idecl.(ind_projs))).
  { apply All2_app; [|exact (PCUICRecordEta.type_projections (wfΣ := wfΣ) hd hlen htR)].
    eapply All2_impl; [exact hpty|]. intros ? ? h _. exact h. }
  assert (hall' : All2 (fun a A => (∑ s, typing Σ Δ' A (tSort s)) -> typing Σ Δ' a A)
    (args' ++ mapi (fun k _ => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k) W') idecl.(ind_projs))
    (ptys' ++ mapi (fun i pd => subst0 (W' :: List.rev args') pd.(proj_type)@[u']) idecl.(ind_projs))).
  { apply All2_app; [|exact (PCUICRecordEta.type_projections (wfΣ := wfΣ) hd hlen' hWR')].
    eapply All2_impl; [exact hpty'|]. intros ? ? h _. exact h. }
  (* the constructor type at the two instances *)
  destruct (@deep_ind_params_subslet cf Σ wfΣ norm Γ _ mdecl idecl u t args (proj1 (proj1 hd)) htR hlen)
    as [cu _].
  destruct (@deep_ind_params_subslet cf Σ wfΣ norm Δ' _ mdecl idecl u' W' args' (proj1 (proj1 hd))
    hWR' hlen') as [cu' _].
  pose proof (hC := type_Construct Σ [] p.(proj_ind) 0 u mdecl idecl cdecl localenv_nil (proj1 hd) cu).
  pose proof (hC' := type_Construct Σ [] p.(proj_ind) 0 u' mdecl idecl cdecl localenv_nil (proj1 hd) cu').
  destruct (PCUICValidityFull.validity_sort_full hC) as [sC hCt].
  destruct (PCUICValidityFull.validity_sort_full hC') as [sC' hCt'].
  pose proof (hcmp := normal_instance_cmp eu).
  assert (hptl : #|ptys| = #|args|) by exact (eq_sym (All2_length hpty)).
  assert (hptl' : #|ptys'| = #|args'|) by exact (eq_sym (All2_length hpty')).
  assert (hal : #|args| = #|args'|) by (rw hlen hlen'; reflexivity).
  (* the arguments *)
  assert (harg : forall k a a' A0 A0',
    nth_error (args ++ mapi (fun k _ => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k) t)
      idecl.(ind_projs)) k = Some a ->
    nth_error (args' ++ mapi (fun k _ => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k) W')
      idecl.(ind_projs)) k = Some a' ->
    nth_error (ptys ++ mapi (fun i pd => subst0 (t :: List.rev args) pd.(proj_type)@[u])
      idecl.(ind_projs)) k = Some A0 ->
    nth_error (ptys' ++ mapi (fun i pd => subst0 (W' :: List.rev args') pd.(proj_type)@[u'])
      idecl.(ind_projs)) k = Some A0' ->
    arg_rel Γ Δ' A0 A0' a a').
  { intros k a a' A0 A0' ea ea' eA0 eA0'.
    destruct (lt_dec k #|args|) as [hk|hk].
    - rw nth_error_app_lt in ea; [exact hk|]. rw nth_error_app_lt in ea'; [lia|].
      apply ar_clos. exact (All2_nth_error _ _ _ hpargs ea ea').
    - apply Nat.nlt_ge in hk.
      rw nth_error_app_ge in ea; [exact hk|]. rw nth_error_app_ge in ea'; [lia|].
      rw nth_error_app_ge in eA0; [lia|]. rw nth_error_app_ge in eA0'; [lia|].
      rw hptl in eA0. rw hptl' -hal in eA0'. rw -hal in ea'.
      rw !nth_error_mapi in ea ea' eA0 eA0'.
      destruct (nth_error idecl.(ind_projs) (k - #|args|)) as [pd|] eqn:epd;
        cbn in ea, ea', eA0, eA0'; [|discriminate ea].
      injection ea as <-. injection ea' as <-. injection eA0 as <-. injection eA0' as <-.
      assert (hq : declared_projection Σ (mkProjection p.(proj_ind) mdecl.(ind_npars) (k - #|args|))
        mdecl idecl cdecl pd) by exact (conj (proj1 hd) (conj epd eq_refl)).
      apply (ar_red _ _ _ _ _ _
        (tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) (k - #|args|)) T)
        (tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) (k - #|args|)) T')).
      + exact (whred_proj _ rT).
      + exact (whred_proj _ rT').
      + exact (cr_proj _ _ _ _ _ _ hc).
      + exact (proj_retype hq hlen hRT rT).
      + exact (proj_retype hq hlen' hRT' rT'). }
  assert (hlenl : #|args ++ mapi (fun k _ => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k) t)
      idecl.(ind_projs)| =
    #|args' ++ mapi (fun k _ => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k) W')
      idecl.(ind_projs)|) by (rw !length_app !mapi_length; lia).
  pose proof (walk := tele_rel_walk w w' _ _ _ _ [] [] _ _ sC sC' ids ids _ _ _ _
    (subst_ids _) (subst_ids _) hlenl (ctor_type_rigid (wfΣ := wfΣ) htel hCtorLF (proj1 hd))
    (uctx_refl _ []) (ueq_type_of_constructor _ _ _ _ hcmp) hCt hCt'
    (well_subst_nil w) (well_subst_nil w') (clos_sub_ids Σ Γ Δ')
    (PCUICRecordEta.prod_telescope_app hpar hfl) hall (PCUICRecordEta.prod_telescope_app hpar' hfl') hall' harg).
  pose proof (ens := IHs Δ' _ _ _ ns' _ w w' hctx walk whred_refl hsp').
  cbn [normal_form_eqb]. rw !eqb_refl eu ens. reflexivity.
Qed.

(** * The deep closure lemma

    By induction on the left derivation. The rules for sorts, products,
    abstractions and applied variables are proved; the others are the open
    obligation. Neutrals other than applied variables are not related by
    [neutral_rel] yet, so their rules are vacuous here and their content is
    in the open obligation for the terms and types they normalize. *)
Theorem deep_closure {j} (h : normal_derivation Σ j) : K_prop j.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  induction h; try exact tt.
  Local Ltac no_neutral_head :=
    intros zΔ zN' zn zA zs zw zw' zctx zhN zD; exfalso;
    destruct (neutral_rel_atom zhN) as [zei _];
    first [discriminate zei|rw atom_head_mkApps in zei; discriminate zei].
  - exact (K_type_red h1 IHh2).
  - eapply K_type_sort; eassumption.
  - eapply K_type_prod; eassumption.
  - eapply K_type_ind; eassumption.
  - eapply K_type_neutral; eassumption.
  - eapply K_normal_irrel; eassumption.
  - eapply K_normal_red; eassumption.
  - eapply K_normal_sort; eassumption.
  - eapply K_normal_prod; eassumption.
  - eapply K_normal_fun; eassumption.
  - eapply K_normal_ind; eassumption.
  - eapply K_normal_construct; eassumption.
  - eapply K_normal_record; eassumption.
  - eapply K_normal_cofix; eassumption.
  - eapply K_normal_neutral; try eassumption. eapply dn_normal_neutral; eassumption.
  - apply K_spine_nil.
  - eapply K_spine_cons; eassumption.
  - eapply K_spine_let; eassumption.
  - eapply K_spine_step; eassumption.
  - eapply K_neutral_rel; eassumption.
  - eapply K_neutral_const; eassumption.
  - eapply K_neutral_app; eassumption.
  - eapply K_neutral_proj; eassumption.
  - no_neutral_head.
  - no_neutral_head.
  - no_neutral_head.
  - no_neutral_head.
  - eapply K_neutral_red; eassumption.
  - apply K_context_nil.
  - eapply K_context_assum; eassumption.
  - intros zΔ zΞ zn zw zw' zctx zwx zwx' zh zD. exfalso. inversion zh.
  - apply K_branches_nil.
  - eapply K_branches_cons; eassumption.
  - apply K_mfix_nil.
  - eapply K_mfix_cons; eassumption.
Qed.

End Deep.

(** * The closure lemma, as it is used *)
Section ClosureLemma.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).
Context (hirr : forall Ξ Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> irrel_step_inst (Σ := Σ) Ξ Δ σ).
Context (hob : ClosureObligations Σ).
Context (hCtorLF : ctor_args_let_free Σ).

Context (hopen : KOpenObligation (Σ := Σ)).

(** A typed term is a closure related to itself: normalization provides its
    normal form, and a proof is related to itself as a proof. *)
Lemma clos_rel_refl {Γ t A} : wf_local Σ Γ -> typing Σ Γ t A -> clos_rel Σ Γ Γ t t.
Proof using wfΣ norm.
  intros w ht. destruct (PCUICValidityFull.validity_sort_full ht) as [s hA].
  destruct (Sort.is_prop s) eqn:p.
  - destruct s; try discriminate p. apply cr_proof; exists A; exact (ht, hA).
  - destruct (deep_normalization_in Γ t A s ht hA) as (nA & n & h).
    apply (clos_rel_of_nf eq_refl); [|exact (well_subst_ids w)|exact (well_subst_ids w)].
    exact (nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ p p h h (normal_form_eqb_refl _ _)
      (normal_form_eqb_refl _ _)).
Qed.

(** A well-formed context is related to itself. *)
Lemma ctx_rel_refl {Γ} : wf_local Σ Γ -> ctx_rel (Σ := Σ) Γ Γ.
Proof using wfΣ norm.
  intro w. repeat split.
  - intros i b e. exists b. split; [exact e|].
    destruct (nth_error Γ i) as [d|] eqn:ed; [|discriminate e]. cbn in e. noconf e.
    pose proof (PCUICWeakeningTyp.All_local_env_nth_error_weaken wfΣ w ed) as hj.
    destruct hj as (hb & _). cbn in hb.
    match goal with H : decl_body d = Some b |- _ => rw H in hb end. cbn in hb.
    exact (clos_rel_refl w hb).
  - intros i b' e. now exists b'.
  - intros i d d' e e'. rw e in e'. noconf e'.
    pose proof (PCUICWeakeningTyp.All_local_env_nth_error_weaken wfΣ w e) as hj.
    destruct hj as (_ & s & ht & _). cbn in ht. exact (clos_rel_refl w ht).
Qed.

(** Related closures that are types have equal normal forms. *)
Theorem closure_type {Δ Δ' T T' n n' s s'} :
  wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' -> clos_rel Σ Δ Δ' T T' ->
  deep_type Σ Δ T n s -> deep_type Σ Δ' T' n' s' -> normal_form_eqb Σ n n' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w w' hctx hc D D'.
  exact (deep_closure hInj gaps htel hHead hirr hob hCtorLF hopen D Δ' T T' n' s'
    w w' hctx hc whred_refl (deep_type_typing _ _ _ _ _ D) D').1.
Qed.

(** Related closures that are terms at related types have equal normal
    forms. *)
Theorem closure_term {Δ Δ' T T' A A' n n' nA nA' s s'} :
  wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
  clos_rel Σ Δ Δ' T T' -> clos_rel Σ Δ Δ' A A' ->
  deep_normal Σ Δ T n A nA s -> deep_normal Σ Δ' T' n' A' nA' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w w' hctx hc hcA D D'.
  exact (deep_closure hInj gaps htel hHead hirr hob hCtorLF hopen D Δ' T T' A' n' nA' s'
    w w' hctx hc whred_refl (deep_normal_typing _ _ _ _ _ _ D).2 hcA D').1.
Qed.

(** Related telescopes along related arguments have spines with equal
    normal forms. This is the closure lemma at a spine judgment, which the
    congruences of data consume. *)
Theorem closure_spine {Δ Δ' T T' args args' ns ns' U U'} :
  wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
  tele_rel (Σ := Σ) Δ Δ' T T' args args' ->
  normal_derivation Σ (nj_spine Δ T args ns U) ->
  normal_derivation Σ (nj_spine Δ' T' args' ns' U') ->
  normal_form_eqb Σ ns ns' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w w' hctx htl D D'.
  exact (deep_closure hInj gaps htel hHead hirr hob hCtorLF hopen D Δ' T T' args' ns' U'
    w w' hctx htl whred_refl D').
Qed.

(** Related contexts have equal normal forms. This is the closure lemma at
    a context judgment. *)
Theorem closure_context {Δ Δ' Ξ Ξ' nΞ nΞ'} :
  wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
  wf_local Σ (Δ ,,, Ξ) -> wf_local Σ (Δ' ,,, Ξ') -> ctxs_rel (Σ := Σ) Δ Δ' Ξ Ξ' ->
  normal_derivation Σ (nj_context Δ Ξ nΞ) -> normal_derivation Σ (nj_context Δ' Ξ' nΞ') ->
  normal_form_eqb Σ nΞ nΞ' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w w' hctx wx wx' h D D'.
  exact (deep_closure hInj gaps htel hHead hirr hob hCtorLF hopen D Δ' Ξ' nΞ'
    w w' hctx wx wx' h D').
Qed.

(** Related branches have equal normal forms. This is the closure lemma at
    a branches judgment. *)
Theorem closure_branches {Δ Δ' ci mdecl idecl p p' k ctors brs brs' nbs nbs'} :
  wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
  branches_rel (Σ := Σ) Δ Δ' ci mdecl idecl p p' k ctors brs brs' ->
  normal_derivation Σ (nj_branches Δ ci mdecl idecl p k ctors brs nbs) ->
  normal_derivation Σ (nj_branches Δ' ci mdecl idecl p' k ctors brs' nbs') ->
  normal_form_eqb Σ nbs nbs' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w w' hctx h D D'.
  exact (deep_closure hInj gaps htel hHead hirr hob hCtorLF hopen D Δ' p' brs' nbs'
    w w' hctx h D').
Qed.

(** Related mutual fixpoints have blocks with equal normal forms. This is
    the closure lemma at a mutual-fixpoint judgment. *)
Theorem closure_mfix {Δ Δ' Ξ Ξ' ds ds' nds nds'} :
  wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
  wf_local Σ (Δ ,,, Ξ) -> wf_local Σ (Δ' ,,, Ξ') -> ctx_rel (Σ := Σ) (Δ ,,, Ξ) (Δ' ,,, Ξ') ->
  mfix_rel (Σ := Σ) Δ Δ' Ξ Ξ' ds ds' ->
  normal_derivation Σ (nj_mfix Δ Ξ ds nds) -> normal_derivation Σ (nj_mfix Δ' Ξ' ds' nds') ->
  normal_form_eqb Σ nds nds' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w w' hctx wx wx' hctxx hm D D'.
  exact (deep_closure hInj gaps htel hHead hirr hob hCtorLF hopen D Δ' Ξ' ds' nds'
    w w' hctx wx wx' hctxx hm D').
Qed.

(** Terms with equal normal forms, in one context, are related closures. *)
Lemma clos_rel_of_equal_nf {Γ t t' n n' A A' nA nA' s s'} :
  wf_local Σ Γ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ t' n' A' nA' s' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nA nA' = true ->
  clos_rel Σ Γ Γ t t'.
Proof using wfΣ.
  intros w h h' e eA.
  pose proof (clos_rel_of_normal w w eq_refl (well_subst_ids w) (well_subst_ids w)
    (clos_sub_ids Σ Γ Γ) h h' e eA) as hc.
  now rw !subst_ids in hc.
Qed.

(** Completeness of the comparator for the application congruence: the
    first consumer of the closure lemma (section 3.3 of the plan). The two
    applications are related closures because their functions and their
    arguments are, and no declarative conversion is inverted. *)
Theorem complete_app {Γ f f' a a' T T' nf nf' F F' nF nF' sF sF' na na' A A' nA nA' sA sA'
    n n' nT nT' s s'} :
  wf_local Σ Γ ->
  deep_normal Σ Γ f nf F nF sF -> deep_normal Σ Γ f' nf' F' nF' sF' ->
  normal_form_eqb Σ nf nf' = true -> normal_form_eqb Σ nF nF' = true ->
  deep_normal Σ Γ a na A nA sA -> deep_normal Σ Γ a' na' A' nA' sA' ->
  normal_form_eqb Σ na na' = true -> normal_form_eqb Σ nA nA' = true ->
  clos_rel Σ Γ Γ T T' ->
  deep_normal Σ Γ (tApp f a) n T nT s -> deep_normal Σ Γ (tApp f' a') n' T' nT' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w hf hf' ef eF ha ha' ea eA hcT D D'.
  refine (closure_term w w (ctx_rel_refl w) _ hcT D D').
  apply cr_app.
  - exact (clos_rel_of_equal_nf w hf hf' ef eF).
  - exact (clos_rel_of_equal_nf w ha ha' ea eA).
Qed.

End ClosureLemma.
