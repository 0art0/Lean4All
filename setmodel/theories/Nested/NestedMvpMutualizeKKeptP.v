(* Distributed under the terms of the MIT license. *)
(** * Run 80 (D79-1): product congruence with conversion in binder domains

    [mvp_pcv dcv T Γ s B] relates two products [tProd na s1 s2 A C] and
    [tProd na' s1 s2 A' C'] with the same relevance and sorts, compared at
    [s = sort_of_product s1 s2]: the domains are equal, related by the inner
    oracle [dcv] (e.g. a delta step, [mvp_cv_cong]) or again by [mvp_pcv];
    the codomains likewise, under the binder of the left side.  This is the
    rule [conv_Prod], so the oracle is sound in the typed-conversion form
    [mvp_cv_conv_sound] whenever [dcv] is ([mvp_pcv_conv_sound]), not only in
    the weak form [mvp_cv_sound].

    [mvp_cv_pc decls] is [mvp_cv_cong decls] (head delta on both sides,
    congruence on inductives and applications) closed under that product
    congruence: it accepts [Π (Γ : context). X] against
    [Π (Γ : list (context_decl ..)). X], which [mvp_cv_d2] refuses (run 78,
    constructor [type_Case] of [typing]).  Structural, no fuel. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICWfUniverses
  PCUICGuardSpecification PCUICClosedTyp.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpConv.
Set Default Goal Selector "!".

Section ConvP.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context (dcv : context -> Sort.t -> term -> term -> bool).

Fixpoint mvp_pcv (T : term) (Γ : context) (s : Sort.t) (B : term) {struct T} : bool :=
  match T, B with
  | tProd na s1 s2 A C, tProd na' s1' s2' A' C' =>
    let Γ' := Γ ,, vass na s1 A in
    (binder_relevance na == binder_relevance na') && (s1 == s1') && (s2 == s2') &&
    (s == Sort.sort_of_product s1 s2) && (relevance_of_sort s1 == binder_relevance na) &&
    mvp_check_app lk oki Γ A (tSort s1) &&
    (if A == A' then true else if dcv Γ s1 A A' then true else mvp_pcv A Γ s1 A') &&
    (if C == C' then mvp_check_app lk oki Γ' C (tSort s2)
     else if dcv Γ' s2 C C' then true else mvp_pcv C Γ' s2 C')
  | _, _ => false
  end.

Definition mvp_cv_p (Γ : context) (s : Sort.t) (T B : term) : bool := mvp_pcv T Γ s B.
End ConvP.

(** The congruence oracle closed under products. *)
Definition mvp_cv_pc (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}
  (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_cong lk oki decls Γ s T B then true else mvp_pcv lk oki (mvp_cv_cong lk oki decls) T Γ s B.

Section Sound.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_pcv_conv_sound dcv (hd : mvp_cv_conv_sound Σ dcv) T : forall Γ s B,
  mvp_pcv lk oki dcv T Γ s B -> wf_local Σ Γ -> wf_universes Σ T -> wf_universes Σ B ->
  convSpec0 typing Σ Γ T B (tSort s).
Proof.
  induction T as [| | | | |na s1 s2 A IHA C IHC| | | | | | | | | | | | | | ]; intros Γ s0 B; cbn; try discriminate.
  destruct B as [| | | | |na' s1' s2' A' C'| | | | | | | | | | | | | | ]; try discriminate.
  cbv zeta.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [en es1] es2] es] er] hcA] hA] hC] hw hu hu'.
  apply eqb_eq in en. apply eqb_eq in es1. apply eqb_eq in es2. apply eqb_eq in es. apply eqb_eq in er.
  subst s1' s2' s0.
  move/and4P: hu => [hus1 hus2 huA huC]. move/and4P: hu' => [_ _ huA' huC'].
  have tA : Σ ;;; Γ |- A : tSort s1 := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ A _ hcA hw huA.
  have lA : lift_typing typing Σ Γ (j_vass_s na A s1).
  { split; [exact tt|]. exists s1. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
  have hw' : wf_local Σ (Γ ,, vass na s1 A) by (apply All_local_env_snoc; [exact hw|exact lA]).
  have cA : convSpec0 typing Σ Γ A A' (tSort s1).
  { destruct (A == A') eqn:e.
    - apply eqb_eq in e. subst A'. exact (conv_Refl typing Σ Γ _ _ tA).
    - destruct (dcv Γ s1 A A') eqn:hdc.
      + destruct (hd Γ s1 A A' hdc hw huA huA') as [e'|c]; [|exact c].
        subst A'. rw eqb_refl in e. discriminate.
      + exact (IHA Γ s1 A' hA hw huA huA'). }
  have cC : convSpec0 typing Σ (Γ ,, vass na s1 A) C C' (tSort s2).
  { destruct (C == C') eqn:e.
    - apply eqb_eq in e. subst C'.
      exact (conv_Refl typing Σ _ _ _ (mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) _ C _ hC hw' huC)).
    - destruct (dcv (Γ ,, vass na s1 A) s2 C C') eqn:hdc.
      + destruct (hd _ s2 C C' hdc hw' huC huC') as [e'|c]; [|exact c].
        subst C'. rw eqb_refl in e. discriminate.
      + exact (IHC _ s2 C' hC hw' huC huC'). }
  refine (conv_Prod typing Σ Γ na na' A A' C C' s1 s1 s2 s2 _ _ _ _ _ lA cA cC).
  - exact en.
  - reflexivity.
  - now apply/wf_sort_reflect.
  - reflexivity.
  - now apply/wf_sort_reflect.
Qed.

Lemma mvp_cv_p_conv_sound dcv (hd : mvp_cv_conv_sound Σ dcv) : mvp_cv_conv_sound Σ (mvp_cv_p lk oki dcv).
Proof.
  intros Γ s T B h hw hu hu'. right. exact (mvp_pcv_conv_sound dcv hd T Γ s B h hw hu hu').
Qed.

Theorem mvp_cv_pc_conv_sound decls : mvp_cv_conv_sound Σ (mvp_cv_pc lk oki decls).
Proof.
  pose proof (@mvp_cv_cong_conv_sound lk oki orc cf gc pc pst gcc Σ wfΣ hlk hoki hup decls) as hc.
  intros Γ s T B. rw /mvp_cv_pc. destruct (mvp_cv_cong lk oki decls Γ s T B) eqn:h.
  - intros _. exact (hc Γ s T B h).
  - intros h'. exact (mvp_cv_p_conv_sound _ hc Γ s T B h').
Qed.

Corollary mvp_cv_pc_sound decls : mvp_cv_sound Σ (mvp_cv_pc lk oki decls).
Proof. exact (mvp_cv_sound_of_conv Σ wfΣ _ (mvp_cv_pc_conv_sound decls)). Qed.
End Sound.

(* ---- run 211: merged from NestedMvpMutualizeKKeptP.v ---- *)
(** * R1′ re-check with conversion in binder domains (run 80, D79-1)

    Same as [NestedMvpMutualizeKKept], with the conversion oracle of the
    check extended by [mvp_cv_pc] ([NestedMvpConvP]): head delta and
    congruence closed under products, so that a binder domain may be
    delta-unfolded ([Π (Γ : context). X] against
    [Π (Γ : list (context_decl ..)). X], constructor [type_Case] of
    [typing]).  The extension is sound in the typed-conversion form
    ([mvp_cv_pc_conv_sound]); here only its weak form is consumed. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault PCUICWfUniverses
  PCUICGuardSpecification.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import NestedMvpIContainer NestedMvpCompile NestedMvpInfer NestedMvpConv NestedMvpConvD NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizePos NestedMvpMutualizeKLast NestedMvpMutualizeKCheck NestedMvpMutualizeKKept.
Set Default Goal Selector "!".

Definition mvp_k_cvp {orc : mvp_orc} (lk : kername -> option global_decl) (decls : global_declarations)
  : context -> Sort.t -> term -> term -> bool :=
  fun Γ s T B => mvp_k_cv lk decls Γ s T B || mvp_cv_pc lk mvp_poly_inst decls Γ s T B.

Lemma mvp_k_cvp_sound {orc : mvp_orc} {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) (wfΣ : wf Σ) lk
  (hlk : forall k, lk k = lookup_env Σ.1 k) {hup : mvp_up_sound (global_constraints Σ.1)} decls :
  mvp_cv_sound Σ (mvp_k_cvp lk decls).
Proof.
  intros Γ s T B. unfold mvp_k_cvp.
  destruct (mvp_k_cv lk decls Γ s T B) eqn:h1; cbn; intros h.
  - exact (mvp_k_cv_sound Σ wfΣ lk hlk (hup := hup) decls Γ s T B h1).
  - exact (mvp_cv_pc_sound lk mvp_poly_inst Σ wfΣ hlk (@mvp_poly_inst_sound _ Σ) (hup := hup) decls Γ s T B h).
Qed.

Definition mvp_k_keptb_stdp {orc : mvp_orc} {cf : checker_flags} (Σ0 : global_env) (kn : kername)
  (md : mutual_inductive_body) : bool :=
  let d := Σ0.(declarations) in
  mvp_k_keptb (lookup_global d) (mvp_ext_lookup d kn md) (mvp_k_cvp (lookup_global d) d)
    (mvp_k_cvp (mvp_ext_lookup d kn md) d) (wf_universes (Σ0, md.(ind_universes))) kn md.

Section KKeptP.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags} (cs : list kername).
#[local] Instance mvp_kkp_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable.
Local Abbreviation mk := (mvp_mutualize_k cs).

Theorem mvp_k_wf_kept_chkp univs retro rest kn md {hup : mvp_up_sound univs.2} :
  let d' := (mk rest).1 in
  let md' := mvp_rename_mib (mvp_rho (mk rest).2) md in
  let Σ0 := mk_global_env univs d' retro in
  mvp_k_replb cs kn md = false ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  fresh_global kn d' -> on_udecl univs md.(ind_universes) ->
  on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing)
    (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_k_keptb_stdp Σ0 kn md' ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro).
Proof.
  intros d' md' Σ0 hr wfr f hud onS hk.
  have hupΣ : mvp_up_sound (global_constraints Σ0) := hup.
  have hlka := mvp_ext_lookup_spec (Σ0, md'.(ind_universes)) kn md'.
  have wfa := @mvp_k_wfa _ _ structural_guard_checker_correct _ Σ0 kn md' wfr _ _ (fun _ => eq_refl) hupΣ _ _
    (mvp_k_cvp_sound (pst := mvp_kkp_pst) (gcc := structural_guard_checker_correct) (Σ0, md'.(ind_universes)) wfr _ (fun _ => eq_refl) (hup := hupΣ) _) _ (fun _ h => h) hk f hud.
  have hs : forall i b, nth_error md'.(ind_bodies) i = Some b -> mvp_k_sorts_ok Σ0 md' b
    := fun i b hi => mvp_k_sorts_ok_of_source (mk_global_env univs rest retro, md.(ind_universes)) (Σ0, md'.(ind_universes)) kn md _ eq_refl onS i b hi
         (mvp_k_keptb_nsp (cf := cf) _ _ _ _ _ _ _ _ _ hk hi).
  have onI := @mvp_k_on_inductive _ _ structural_guard_checker_correct _ Σ0 kn md' wfr _ _ (fun _ => eq_refl) hlka hupΣ _ _
    (mvp_k_cvp_sound (pst := mvp_kkp_pst) (gcc := structural_guard_checker_correct) (Σ0, md'.(ind_universes)) wfr _ (fun _ => eq_refl) (hup := hupΣ) _) _ (fun _ h => h) (fun _ h => h) wfa
    (mvp_k_cvp_sound (pst := mvp_kkp_pst) (gcc := structural_guard_checker_correct) (arities_env (Σ0, md'.(ind_universes)) kn md') wfa _ hlka (hup := hupΣ) _) hk hs.
  exact (mvp_k_wf_kept_tp cs univs retro rest kn md hr wfr f hud onI).
Qed.

End KKeptP.
