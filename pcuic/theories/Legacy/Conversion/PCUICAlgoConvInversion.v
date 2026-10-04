(* Distributed under the terms of the MIT license. *)
(** Conversion from matching normal forms, and the conditional assembly of
   soundness and completeness. Unary normalization, Property 1, endpoint
   typing and type-comparison completeness are kept separate. Term inversion
   follows from the latter through the fresh-variable comparison theorem.
   No binary normalization field is assumed here. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICCases PCUICEquality PCUICCumulativitySpec PCUICTyping
     PCUICGlobalEnv PCUICCumulTypingCore PCUICCumulTyping PCUICTypeJoin
     PCUICOpenStatementsCore.
From MetaRocq.PCUIC Require Import PCUICClosedTyp PCUICContextConversionTyp
     PCUICWeakeningTyp PCUICValidity PCUICValidityFull PCUICWfUniverses PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICConvCheck PCUICConvCheckSubst
     PCUICNormalSound PCUICNormalReduction PCUICNormalComplete PCUICNormal
     PCUICNormalForms PCUICNormalInjectivity PCUICNormalSpine PCUICAlgoConv PCUICAlgoConvCompleteness
     PCUICCaseDiscriminator PCUICNormalDet PCUICNormalFormEquality PCUICNormalCumulTyping
     PCUICNormalRecord PCUICNormalComparison PCUICCumulTyping.
From MetaRocq.PCUIC.Conversion Require PCUICNormalHeadSound.
From MetaRocq.PCUIC Require Import PCUICSortRelevance PCUICValidityProj.
From MetaRocq.PCUIC Require PCUICTelescopeChain PCUICIotaTyping PCUICRecordEta PCUICIndSpine.
From MetaRocq.PCUIC Require Import PCUICSigmaCalculus PCUICCasePredicate.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainProdInj.
From MetaRocq.PCUIC.Conversion Require PCUICAlgoConvRecord PCUICDeepTypeJoin
     PCUICAlgoConvBeta PCUICAlgoConvReduction PCUICConvCheckSound.
From MetaRocq.PCUIC.Conversion Require PCUICFixContext PCUICNormalCaseRelevance.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition neutral_nf (n : normal_form) : bool :=
  match n with
  | nfRel _ | nfConst _ _ | nfApp _ _ _ _ | nfCase _ _ _ _ _ _ _ _ _ _
  | nfProj _ _ _ | nfFix _ _ _ => true
  | _ => false
  end.

Lemma neutral_nf_eqb {phi n m} :
  neutral_nf n = true -> normal_form_eqb phi n m = true -> neutral_nf m = true.
Proof. destruct n, m; cbn; congruence. Qed.

Lemma neutral_nf_eqb_r {phi n m} :
  neutral_nf m = true -> normal_form_eqb phi n m = true -> neutral_nf n = true.
Proof. destruct n, m; cbn; congruence. Qed.

Definition neutral_nf_property (j : normalization_judgment) : Type :=
  match j with nj_neutral _ _ n _ _ => neutral_nf n = true | _ => True end.

Lemma normal_derivation_neutral_nf {cf : checker_flags} {Σ} j (h : @normal_derivation cf Σ j) :
  neutral_nf_property j.
Proof. induction h; cbn in *; auto. Qed.

(** A neutral on one side, a normal form of another shape on the other. *)
Ltac neutral_absurd :=
  exfalso;
  match goal with
  | h : normal_derivation _ (nj_neutral _ _ ?m _ _), e : normal_form_eqb _ _ ?m = true |- _ =>
      pose proof (neutral_nf_eqb_r (normal_derivation_neutral_nf _ h) e) as Hneu;
      cbn in Hneu; discriminate Hneu
  | h : normal_derivation _ (nj_neutral _ _ ?n _ _), e : normal_form_eqb _ ?n _ = true |- _ =>
      pose proof (neutral_nf_eqb (normal_derivation_neutral_nf _ h) e) as Hneu;
      cbn in Hneu; discriminate Hneu
  end.

Ltac nf_discr :=
  match goal with h : normal_form_eqb _ _ _ = true |- _ => cbn in h; discriminate h end.

Section ToConv.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : CumulTypingStatement Σ) (hSorts : SortCoherence Σ)
  (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ)
  (hCtorParams : @PCUICRecordEta.ctor_param_telescope cf Σ)
  (hRecordProjs : @PCUICRecordEta.record_proj_telescope cf Σ).

Local Abbreviation spec Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).
Local Abbreviation eqbN n m := (normal_form_eqb Σ n m = true).
(** [mv Γ Δ]: the context [Γ] is below [Δ], so that judgments in [Δ] move to
    [Γ]. The right-hand derivation of a comparison lives in [Δ]. *)
Local Abbreviation mv Γ Δ := (ctx_move Σ Γ Δ).

(** ** Moving along a context relation *)

Lemma mv_typing {Γ Δ t A} : mv Γ Δ -> typing Σ Δ t A -> typing Σ Γ t A.
Proof using wfΣ. intros [hc [hw _]] h. exact (context_cumulativity_typing hc hw h). Qed.

Lemma mv_spec {Γ Δ t u A} : mv Γ Δ -> spec Δ t u A -> spec Γ t u A.
Proof using wfΣ. intros [hc [hw _]] h. exact (context_cumulativity_cumulSpec0 hc hw h). Qed.

Lemma mv_wf {Γ Δ} : mv Γ Δ -> wf_local Σ Γ.
Proof using Type. intros [_ [hw _]]. exact hw. Qed.

(** Sort comparisons follow from coherence of two typings of one type. *)
Lemma sorts_agree {Γ A s s'} :
  typing Σ Γ A (tSort s) -> typing Σ Γ A (tSort s') -> normal_sort_eqb Σ s s' = true.
Proof using hSorts.
  intros h h'. apply normal_sort_eqb_spec. exact (hSorts _ _ _ _ h h').
Qed.

Lemma spec_sort_retype {Γ t u s s'} :
  spec Γ t u (tSort s') -> typing Σ Γ t (tSort s) -> spec Γ t u (tSort s).
Proof using wfΣ gaps hSorts.
  intros h ht. pose proof (ht' := (spec_typed gaps h).1).
  exact (conv_retype_sort_eqb (typing_wf_local ht) (typing_wf_sort wfΣ ht)
           (typing_wf_sort wfΣ ht') (sorts_agree ht ht') h).
Qed.

Lemma eqb_relevance {r r' : relevance} : eqb r r' = true -> r = r'.
Proof. intro h. now apply eqb_eq. Qed.

(** ** Declarative spines

    A declarative spine along the LEFT telescope: its lets and steps are the
    ones a normalization derivation took, so a rigid telescope has none. *)
Inductive spine_rel (Γ : context) : term -> list term -> list term -> term -> Type :=
| sr_nil T : spine_rel Γ T [] [] T
| sr_cons na A B a a' args args' T s :
    typing Σ Γ (tProd na A B) (tSort s) ->
    spec Γ a a' A ->
    spine_rel Γ (B {0 := a}) args args' T ->
    spine_rel Γ (tProd na A B) (a :: args) (a' :: args') T
| sr_let na b B U s args args' T' :
    typing Σ Γ (tLetIn na b B U) (tSort s) ->
    spine_rel Γ (U {0 := b}) args args' T' ->
    spine_rel Γ (tLetIn na b B U) args args' T'
| sr_step T U s args args' T' :
    typing Σ Γ T (tSort s) -> whred1 Σ Γ T U -> spec Γ T U (tSort s) ->
    spine_rel Γ U args args' T' ->
    spine_rel Γ T args args' T'.

Derive Signature for spine_rel.

Lemma spine_rel_length {Γ T l l' T'} : spine_rel Γ T l l' T' -> #|l| = #|l'|.
Proof using Type. induction 1; cbn; congruence. Qed.

(** A product is weak head normal, so no reduction step fires at one: a spine
    that starts at a product either is empty or starts with a comparison at
    the product's domain.  This is what ties the spine to the DECLARED
    telescope, whose entries are exactly those domains. *)
Lemma spine_rel_prod_inv {Γ na A B args args' T'} :
  spine_rel Γ (tProd na A B) args args' T' ->
  (args = [] × args' = []) +
  (∑ a a' args0 args0', (args = a :: args0) × (args' = a' :: args0') ×
     spec Γ a a' A × spine_rel Γ (B {0 := a}) args0 args0' T').
Proof using Type.
  intro h. depelim h.
  - left. exact (eq_refl, eq_refl).
  - right. do 4 eexists. split; [reflexivity|split; [reflexivity|]].
    split; eassumption.
  - depelim w.
Qed.

(** The spine down a let-free telescope IS the two-sided walk down it.  The
    telescope is given in walk order, so its reversal is the context the
    products are built from.  The recursion goes through a SUBSTITUTED
    telescope, so it is on the length rather than on the list. *)
Lemma spine_rel_walk {Γ} n Ξ :
  #|Ξ| <= n ->
  assumption_context (List.rev Ξ) ->
  forall T0 args args' T',
  spine_rel Γ (it_mkProd_or_LetIn (List.rev Ξ) T0) args args' T' ->
  #|args| = #|Ξ| ->
  cumul_ctx_inst (fun Δ0 t u A => spec Δ0 t u A) Γ args args' Ξ.
Proof using Type.
  revert Ξ. induction n as [n IHn] using Wf_nat.lt_wf_rect.
  intros Ξ hn hass T0 args args' T' h hlen.
  destruct Ξ as [|d Ξ0].
  - destruct args; [|discriminate hlen].
    pose proof (e := spine_rel_length h). destruct args'; [|discriminate e].
    constructor.
  - cbn in hn, hass, hlen |- *.
    destruct (assumption_context_app _ _ hass) as [hass0 hassd].
    pose proof (eb := assumption_context_hd _ _ hassd).
    destruct d as [na [b|] A]; [discriminate eb|]. clear eb.
    rw it_mkProd_or_LetIn_app in h. cbn in h.
    destruct (spine_rel_prod_inv h) as [[e _]|[a [a' [args0 [args0' [-> [-> [ca h0]]]]]]]].
    + exfalso. subst args. discriminate hlen.
    + constructor; [exact ca|].
      rw /subst1 subst_it_mkProd_or_LetIn in h0.
      assert (erev : List.rev (subst_telescope [a] 0 Ξ0)
                     = subst_context [a] 0 (List.rev Ξ0)).
      { rw -(List.rev_involutive Ξ0) subst_telescope_subst_context
           !List.rev_involutive. reflexivity. }
      refine (IHn #|Ξ0| _ (subst_telescope [a] 0 Ξ0) _ _ _ _ _ _ _ _).
      * lia.
      * rw (subst_telescope_length [a] 0 Ξ0). lia.
      * rw erev. exact (assumption_context_subst_ctx _ _ _ hass0).
      * rw erev. exact h0.
      * rw (subst_telescope_length [a] 0 Ξ0). now injection hlen.
Qed.

Lemma spine_rel_walk' {Γ Δ T0 args args' T'} :
  assumption_context Δ ->
  spine_rel Γ (it_mkProd_or_LetIn Δ T0) args args' T' ->
  #|args| = #|Δ| ->
  cumul_ctx_inst (fun Δ0 t u A => spec Δ0 t u A) Γ args args' (List.rev Δ).
Proof using Type.
  intros hass h hlen.
  refine (spine_rel_walk #|List.rev Δ| (List.rev Δ) (le_n _) _ _ _ _ _ _ _).
  - rw List.rev_involutive. exact hass.
  - rw List.rev_involutive. exact h.
  - rw List.length_rev. exact hlen.
Qed.

Lemma zeta_type_conv {Γ na b A D s} :
  typing Σ Γ (tLetIn na b A D) (tSort s) ->
  spec Γ (tLetIn na b A D) (D {0 := b}) (tSort s).
Proof using wfΣ.
  intro h. exact (cumulSpec_zeta_at_type Γ _ _ h _ _ _ _ eq_refl).
Qed.

Lemma spine_rel_mkApps {Γ T args args' T'} :
  spine_rel Γ T args args' T' ->
  forall f f', spec Γ f f' T -> spec Γ (mkApps f args) (mkApps f' args') T'.
Proof using wfΣ gaps.
  induction 1 as [T|na A B a a' args args' T s hP ca sr IH
                 |na b B U s args args' T' hT sr IH|T U s args args' T' hT r c sr IH];
    intros f f' hff.
  - exact hff.
  - cbn. apply IH. exact (cumul_App typing Σ Γ Conv f f' a a' na A B s hP hff ca).
  - apply IH. pose proof (c := zeta_type_conv hT).
    exact (cumul_Cumul typing Σ Γ Conv f f' _ _ s hff (spec_typed gaps c).2 c).
  - apply IH. exact (cumul_Cumul typing Σ Γ Conv f f' T U s hff (spec_typed gaps c).2 c).
Qed.

(** An empty spine only unfolds its telescope. *)
Lemma spine_nil_end {Γ T args ns T'} :
  normal_derivation Σ (nj_spine Γ T args ns T') -> args = [] ->
  forall s, typing Σ Γ T (tSort s) -> spec Γ T T' (tSort s).
Proof using wfΣ gaps hSorts.
  intro h. remember (nj_spine Γ T args ns T') as j eqn:ej.
  revert Γ T args ns T' ej.
  induction h; intros Γ0 T0 args0 ns0 T0' ej eargs s0 hT; noconf ej; try discriminate eargs.
  - exact (spec_refl hT).
  - pose proof (c := zeta_type_conv hT).
    exact (spec_trans gaps c (IHh _ _ _ _ _ eq_refl eargs _ (spec_typed gaps c).2)).
  - pose proof (c' := spec_sort_retype c hT).
    exact (spec_trans gaps c' (IHh2 _ _ _ _ _ eq_refl eargs _ (spec_typed gaps c').2)).
Qed.

(** Along a rigid telescope the spine is read at the syntactic domains. *)
Lemma spine_rel_rigid_telescope {Γ T l l' T'} :
  spine_rel Γ T l l' T' -> rigid_pi_telescope T = true ->
  forall tys U, PCUICRecordEta.prod_telescope (Σ := Σ) Γ T l tys U ->
  All3 (fun a a' A => spec Γ a a' A) l l' tys.
Proof using Type.
  induction 1 as [T|na A B a a' args args' T s hP ca sr IH
                 |na b B U s args args' T' hT sr IH|T U s args args' T' hT r c sr IH];
    intro hr.
  - intros tys U hp.
    remember ([] : list term) as l eqn:el in hp.
    induction hp; try discriminate el.
    + constructor.
    + exfalso. exact (rigid_not_let hr).
  - intros tys U hp. depelim hp. constructor; [exact ca|].
    cbn in hr. exact (IH (rigid_pi_subst _ _ _ hr) _ _ hp).
  - exfalso. exact (rigid_not_let hr).
  - exfalso. exact (rigid_no_step hr r).
Qed.

Lemma spine_rel_rigid_conv_spine {Γ T l l' T'} :
  spine_rel Γ T l l' T' -> rigid_pi_telescope T = true ->
  conv_spine (fun Δ t v A => spec Δ t v A) (typing Σ) Γ T l l' T'.
Proof using Type.
  induction 1 as [T|na A B a a' args args' T s hP ca sr IH
                 |na b B U s args args' T' hT sr IH|T U s args args' T' hT r c sr IH];
    intro hr.
  - constructor.
  - eapply cs_cons; [exact hP|exact ca|]. cbn in hr. exact (IH (rigid_pi_subst _ _ _ hr)).
  - exfalso. exact (rigid_not_let hr).
  - exfalso. exact (rigid_no_step hr r).
Qed.

Lemma spine_rel_cofix_conv_spine {Γ T l l' T'} :
  spine_rel Γ T l l' T' -> cofix_telescope T ->
  conv_spine (fun Δ t v A => spec Δ t v A) (typing Σ) Γ T l l' T'.
Proof using wfΣ gaps.
  induction 1 as [T|na A B a a' args args' T s hP ca sr IH
                 |na b B U s args args' T' hT sr IH|T U s args args' T' hT r c sr IH];
    intro hr.
  - constructor.
  - apply cofix_telescope_prod in hr. eapply cs_cons; [exact hP|exact ca|].
    exact (IH (cofix_telescope_subst _ _ _ hr)).
  - apply cofix_telescope_let in hr. eapply cs_let; [exact hT|exact (spec_typed gaps (PCUICConvCheckSound.typed_zeta hT)).2|].
    exact (IH (cofix_telescope_subst _ _ _ hr)).
  - destruct (cofix_telescope_step hr r) as [na [b [B [D [-> [-> hd]]]]]].
    eapply cs_let; [exact hT|exact (spec_typed gaps c).2|].
    exact (IH (cofix_telescope_subst _ _ _ hd)).
Qed.

(** The heads of applied inductives and constructors at two instances the
    comparator identifies. *)
Lemma ind_head_conv {Γ i u u2 args args2 mdecl idecl T1 T2} :
  declared_inductive Σ i mdecl idecl ->
  typing Σ Γ (mkApps (tInd i u) args) T1 ->
  typing Σ Γ (mkApps (tInd i u2) args2) T2 ->
  cmp_universe_instance (compare_universe Σ Conv) u u2 ->
  spec Γ (tInd i u) (tInd i u2) (idecl.(ind_type)@[u]).
Proof using wfΣ.
  intros hd h1 h2 hcmp.
  destruct (PCUICCongrRight.typing_spine_inv h1) as [S1 [hi1 _]].
  destruct (PCUICCongrRight.typing_spine_inv h2) as [S2 [hi2 _]].
  pose proof (w := typing_wf_local h1).
  pose proof (cu := PCUICNormalHeadSound.typed_inductive_instance _ _ _ _ _ _ hd hi1).
  pose proof (cu2 := PCUICNormalHeadSound.typed_inductive_instance _ _ _ _ _ _ hd hi2).
  exact (cumul_Ind typing Σ Γ Conv i u u2 mdecl idecl w hd cu cu2 hcmp).
Qed.

Lemma ctor_head_conv {Γ i k u u2 args args2 mdecl idecl cdecl T1 T2} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  typing Σ Γ (mkApps (tConstruct i k u) args) T1 ->
  typing Σ Γ (mkApps (tConstruct i k u2) args2) T2 ->
  cmp_universe_instance (compare_universe Σ Conv) u u2 ->
  spec Γ (tConstruct i k u) (tConstruct i k u2) (type_of_constructor mdecl cdecl (i, k) u).
Proof using wfΣ.
  intros hd h1 h2 hcmp.
  destruct (PCUICCongrRight.typing_spine_inv h1) as [S1 [hc1 _]].
  destruct (PCUICCongrRight.typing_spine_inv h2) as [S2 [hc2 _]].
  pose proof (w := typing_wf_local h1).
  destruct (PCUICCongrRight.inversion_Construct hc1 _ _ _ eq_refl) as [md1 [id1 [cd1 [hd1 [cu _]]]]].
  destruct (PCUICCongrRight.inversion_Construct hc2 _ _ _ eq_refl) as [md2 [id2 [cd2 [hd2 [cu2 _]]]]].
  destruct (declared_constructor_uniq hd hd1) as [<- [<- <-]].
  destruct (declared_constructor_uniq hd hd2) as [<- [<- <-]].
  exact (cumul_Construct typing Σ Γ Conv i k u u2 mdecl idecl cdecl w hd cu cu2 hcmp).
Qed.

Lemma decl_ne_const_at_type {Γ c u v T T'} :
  typing Σ Γ (tConst c u) T -> typing Σ Γ (tConst c v) T' ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  decl_ne Σ Γ (tConst c u) (tConst c v) T.
Proof using wfΣ.
  clear gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs.
  intros ht. remember (tConst c u) as tc eqn:etc. revert c u etc.
  induction ht; intros kn ui etc hv hcmp; try discriminate etc.
  - noconf etc. eapply dne_Const; try eassumption.
    eapply PCUICNormalHeadSound.typed_constant_instance; eassumption.
  - exact (dne_conv Σ Γ _ _ _ _ _ (IHht1 wfΣ _ _ etc hv hcmp) ht2 c).
Qed.

Lemma inversion_CoFix_data {Γ mfix idx T} :
  typing Σ Γ (tCoFix mfix idx) T ->
  wf_local Σ Γ × cofix_guard Σ Γ mfix ×
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
  wf_cofixpoint Σ mfix.
Proof using Type.
  clear. intro h. remember (tCoFix mfix idx) as t eqn:et. revert mfix idx et.
  induction h; intros mfix0 idx0 et; try discriminate et.
  - noconf et. exact (a, (c, (a0, (a1, i)))).
  - exact (IHh1 _ _ et).
Qed.

Lemma inversion_Fix_data {Γ mfix idx T} :
  typing Σ Γ (tFix mfix idx) T ->
  wf_local Σ Γ × fix_guard Σ Γ mfix ×
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
  wf_fixpoint Σ mfix.
Proof using Type.
  clear. intro h. remember (tFix mfix idx) as t eqn:et. revert mfix idx et.
  induction h; intros mfix0 idx0 et; try discriminate et.
  - noconf et. exact (a, (f, (a0, (a1, i)))).
  - exact (IHh1 _ _ et).
Qed.

(** Two mutual blocks whose definitions are related type by type, and body by
    body once the fixpoint contexts are moved. *)
Lemma mfix_conv_assemble {Γ Δ mfix mfix2} :
  mv Γ Δ ->
  wf_local Σ (Γ ,,, fix_context mfix) ->
  All2 (fun d d2 => (∑ s, spec Γ d.(dtype) d2.(dtype) (tSort s))
                    × (d.(rarg) = d2.(rarg))
                    × eq_binder_annot d.(dname) d2.(dname)) mfix mfix2 ->
  (#|fix_context mfix| = #|fix_context mfix2| ->
   mv (Γ ,,, fix_context mfix) (Δ ,,, fix_context mfix2) ->
   All2 (fun d d2 => spec (Γ ,,, fix_context mfix) d.(dbody) d2.(dbody)
                       (lift0 #|fix_context mfix| d.(dtype))) mfix mfix2) ->
  cumul_mfixpoint (fun Δ t v A => spec Δ t v A) Γ mfix mfix2.
Proof using wfΣ gaps.
  intros hm wfx htys hbods.
  assert (hdata : All2 (fun dn dold =>
          (∑ s, (cumulSpec0 typing Σ Γ Cumul dn.(dtype) dold.(dtype) (tSort s))
                × (Σ ;;; Γ |- dold.(dtype) : tSort s))
          × eq_binder_annot dn.(dname) dold.(dname)) mfix mfix2).
  { eapply All2_impl; [exact htys|]. intros d d2 [[s c] [_ e]].
    split; [|exact e]. exists s. split.
    - eapply cumulSpec0_change_pb; exact c.
    - exact (spec_typed gaps c).2. }
  pose proof (elen := All2_length htys).
  destruct hm as [hc [hw hbo]].
  pose proof (hcx := cumul_ctx_fix_context_move hc wfx hdata).
  assert (hm' : mv (Γ ,,, fix_context mfix) (Δ ,,, fix_context mfix2)).
  { split; [exact hcx|split; [exact wfx|]].
    apply ctx_bodies_eq_app_assumptions.
    - exact hbo.
    - now rw !fix_context_length.
    - apply PCUICFixContext.fix_context_assumptions.
    - apply PCUICFixContext.fix_context_assumptions. }
  pose proof (hb := hbods ltac:(now rw !fix_context_length) hm').
  unfold cumul_mfixpoint.
  set (Ξ := fix_context mfix) in *. clearbody Ξ.
  clear -htys hb. revert hb.
  induction htys as [|d d2 l l2 [[s c] [er en]] htys IH]; intro hb; depelim hb; constructor.
  - exists s. exact (c, (c0, (er, en))).
  - exact (IH hb).
Qed.

Lemma nth_error_firstn_none {A} (l : list A) k i :
  nth_error l i = None -> nth_error (firstn k l) i = None.
Proof.
  intro h. destruct (nth_error (firstn k l) i) eqn:e; [|reflexivity].
  apply nth_error_firstn in e. congruence.
Qed.

(** A neutral fixpoint application stays neutral on every prefix. *)
Lemma whne_fix_prefix {Γ mfix idx args} :
  whne Σ Γ (mkApps (tFix mfix idx) args) ->
  forall k, whne Σ Γ (mkApps (tFix mfix idx) (firstn k args)).
Proof using Type.
  clear. intro h. unfold whne in h.
  remember (nj_whne Γ (mkApps (tFix mfix idx) args)) as j eqn:ej.
  revert args ej. induction h; intros args0 ej kk; noconf ej.
  all: try (pose proof (f_equal head H) as eh; rw ?head_mkApps ?head_tapp in eh;
            cbn [head decompose_app decompose_app_rec] in eh; discriminate eh).
  - exfalso. pose proof (f_equal head H) as eh. rw head_tapp head_mkApps in eh.
    unfold isFixApp in e. rw eh in e. discriminate e.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh1 eh2]. noconf eh1. subst.
    now apply dn_whne_fix_undef.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh1 eh2]. noconf eh1. subst.
    eapply dn_whne_fix_short; [eassumption|]. now apply nth_error_firstn_none.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh1 eh2]. noconf eh1. subst.
    destruct (nth_error (firstn kk args0) narg) eqn:ef.
    + pose proof (ef' := nth_error_firstn _ _ _ _ _ ef). rw e0 in ef'. noconf ef'.
      eapply dn_whne_fix_stuck; eassumption.
    + eapply dn_whne_fix_short; eassumption.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh1 eh2]. noconf eh1. subst.
    destruct (nth_error (firstn kk args0) narg) eqn:ef.
    + eapply dn_whne_fix_irrel; eassumption.
    + eapply dn_whne_fix_short; eassumption.
Qed.

Lemma spine_rel_decl_ne {Γ T args args' T'} :
  spine_rel Γ T args args' T' ->
  forall h h', decl_ne Σ Γ h h' T ->
  (forall k, whne Σ Γ (mkApps h (firstn k args))) ->
  (forall k, whne Σ Γ (mkApps h' (firstn k args'))) ->
  decl_ne Σ Γ (mkApps h args) (mkApps h' args') T'.
Proof using wfΣ gaps.
  induction 1 as [T|na A B a a' args args' T s hP ca sr IH
                 |na b B U s args args' T' hT sr IH|T U s args args' T' hT r c sr IH];
    intros h h' dh w w'.
  - exact dh.
  - cbn. apply IH.
    + exact (dne_App Σ Γ h h' a a' na A B s hP dh ca (w 1) (w' 1)).
    + intro k. exact (w (S k)).
    + intro k. exact (w' (S k)).
  - apply IH; [|exact w|exact w']. pose proof (c := zeta_type_conv hT).
    exact (dne_conv Σ Γ h h' _ _ s dh (spec_typed gaps c).2 c).
  - apply IH; [|exact w|exact w'].
    exact (dne_conv Σ Γ h h' T U s dh (spec_typed gaps c).2 c).
Qed.

Lemma All2i_lower {A B} {P : nat -> A -> B -> Type} {n l l'} :
  All2i P n l l' -> All2i (fun i x y => (n <= i) × P i x y) n l l'.
Proof.
  induction 1; constructor.
  - split; [lia|assumption].
  - eapply All2i_impl; [exact IHX|]. intros i0 x0 y0 [h0 p0]. split; [lia|exact p0].
Qed.

Lemma branches_to_cumul {Γ ci mdecl idecl p p2} k ctors brs brs2 :
  All2i (fun k' cdecl br => ∑ br2 s,
    let cb := case_branch_type ci.(ci_ind) mdecl idecl p br
                (case_predicate_term ci mdecl idecl p) k' cdecl in
    let cb2 := case_branch_type ci.(ci_ind) mdecl idecl p2 br2
                (case_predicate_term ci mdecl idecl p2) k' cdecl in
    (nth_error brs2 (k' - k) = Some br2) ×
    spec (Γ ,,, cb.1) cb.2 cb2.2 (tSort s) ×
    spec (Γ ,,, cb.1) br.(bbody) br2.(bbody) cb.2) k ctors brs ->
  All2i (fun _ cdecl br =>
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)) k ctors brs ->
  All2i (fun _ cdecl br =>
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)) k ctors brs2 ->
  ∑ typs, All3 (cumul_branch (fun Δ t v A => spec Δ t v A) Γ p) brs brs2 typs.
Proof using Type.
  intros h e1. revert brs2 h.
  induction e1 as [k|k cdecl br ctors brs eb tl IH]; intros brs2 h e2.
  - depelim e2. exists []. constructor.
  - destruct brs2 as [|br2x brs2x]; [exfalso; depelim e2|].
    depelim e2. depelim h.
    match goal with hh : eq_context_upto_names (bcontext br2x) _ |- _ => rename hh into eb2 end.
    match goal with hh : All2i _ (S k) ctors brs2x |- _ => rename hh into e2t end.
    destruct s as [br2' [s [hn [_ hb]]]]. rw Nat.sub_diag in hn. cbn in hn. noconf hn.
    assert (tl' : All2i (fun k' cdecl br => ∑ br2 s,
      let cb := case_branch_type ci.(ci_ind) mdecl idecl p br
                  (case_predicate_term ci mdecl idecl p) k' cdecl in
      let cb2 := case_branch_type ci.(ci_ind) mdecl idecl p2 br2
                  (case_predicate_term ci mdecl idecl p2) k' cdecl in
      (nth_error brs2x (k' - S k) = Some br2) ×
      spec (Γ ,,, cb.1) cb.2 cb2.2 (tSort s) ×
      spec (Γ ,,, cb.1) br.(bbody) br2.(bbody) cb.2) (S k) ctors brs).
    { eapply All2i_impl; [exact (All2i_lower h)|]. intros k' c' b' [hle [b2 [s2 [hn2 rest]]]].
      exists b2, s2. split; [|exact rest].
      replace (k' - k) with (S (k' - S k)) in hn2 by lia. exact hn2. }
    destruct (IH _ tl' e2t) as [typs h3].
    exists ((case_branch_type ci.(ci_ind) mdecl idecl p br
               (case_predicate_term ci mdecl idecl p) k cdecl).2 :: typs).
    constructor; [|exact h3].
    split.
    + eapply alpha_eq_trans; [exact eb|]. exact (PCUICChainProdInj.eq_context_upto_names_sym eb2).
    + cbn. rw -(case_branch_context_eq eb). exact hb.
Qed.

Lemma normal_sprop_proof {Γ t n A nA} :
  normal_derivation Σ (nj_normal Γ t n A nA sSProp) -> n = nfProof nA.
Proof using Type.
  intro h. depelim h; [reflexivity|discriminate].
Qed.

Lemma nf_two_shape {phi nl nr ts} :
  normal_form_eqb phi (nfCons nl (nfCons nr nfNil)) ts = true ->
  ∑ nl2 nr2, ts = nfCons nl2 (nfCons nr2 nfNil).
Proof using Type.
  intro h. destruct ts as [| | | | | | | | | | | | | | | | | | | |a ts]; cbn in h; try discriminate h.
  destruct ts as [| | | | | | | | | | | | | | | | | | | |b ts]; cbn in h;
    rw ?andb_false_r in h; try discriminate h.
  destruct ts; cbn in h; rw ?andb_false_r in h; try discriminate h.
  eauto.
Qed.

Lemma All3_app_r {A B C} {P : A -> B -> C -> Type} {l1 l2 m1 m2 n1 n2} :
  #|l1| = #|m1| -> #|l1| = #|n1| ->
  All3 P (l1 ++ l2) (m1 ++ m2) (n1 ++ n2) -> All3 P l2 m2 n2.
Proof using Type.
  induction l1 as [|x l1 IH] in m1, n1 |- *; intros e1 e2 h.
  - destruct m1, n1; try discriminate. exact h.
  - destruct m1, n1; try discriminate. depelim h. cbn in e1, e2. apply (IH m1 n1); [lia|lia|exact h].
Qed.

Lemma mkApps_ind_not_prod {i u args na A B} : mkApps (tInd i u) args <> tProd na A B.
Proof using Type.
  destruct args using rev_ind; [discriminate|]. rw mkApps_app. discriminate.
Qed.

(** The predicate context of a match on a let-free inductive is a context
    of assumptions, and so is the context of each branch of a let-free
    constructor. *)
Lemma case_predctx_assumption {ci mdecl idecl p} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p).
Proof using hIndLF.
  intros hd epctx. pose proof (hass := hIndLF _ _ _ hd).
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  rw (case_predicate_context_eq epctx) /inst_case_predicate_context /inst_case_context.
  apply assumption_context_subst_ctx. apply assumption_context_subst_instance.
  apply (assumption_context_alpha (eq_context_upto_names_sym epctx)).
  rw /ind_predicate_context (expand_lets_ctx_assumption_context _ _ hassp).
  constructor. exact hassi.
Qed.

Lemma case_branch_ctx_assumption {ci mdecl idecl cdecl p br k} :
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  assumption_context (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl).
Proof using hIndLF hCtorLF.
  intros hd halpha.
  pose proof (hass := hIndLF _ _ _ (proj1 hd)).
  destruct (assumption_context_app _ _ hass) as [_ hassp].
  pose proof (hargs := hCtorLF _ _ _ _ _ hd).
  rw (case_branch_context_eq halpha) /inst_case_branch_context /inst_case_context.
  apply assumption_context_subst_ctx. apply assumption_context_subst_instance.
  apply (assumption_context_alpha (eq_context_upto_names_sym halpha)).
  rw /cstr_branch_context (expand_lets_ctx_assumption_context _ _ hassp).
  apply assumption_context_subst_ctx. exact hargs.
Qed.

(** ** Inversions of the right derivation

    A neutral derivation of a given normal form ends with the rule of that
    head, below any number of reductions of the inferred type. *)
Lemma neutral_rel_inv {Δ u j B s'} :
  normal_derivation Σ (nj_neutral Δ u (nfRel j) B s') -> u = tRel j.
Proof using Type. intro h. dependent induction h; auto; congruence. Qed.

Lemma neutral_const_inv {Δ u c ni B s'} :
  normal_derivation Σ (nj_neutral Δ u (nfConst c ni) B s') ->
  ∑ u' A0, (u = tConst c u') × (ni = normal_instance u') × typing Σ Δ (tConst c u') A0.
Proof using Type.
  intro h. dependent induction h; eauto; try congruence.
  injection H as -> ->. do 2 eexists. split; [reflexivity|split; [reflexivity|eassumption]].
Qed.

Lemma neutral_app_inv {Δ u nf2 nA2 nB2 na2 B s'} :
  normal_derivation Σ (nj_neutral Δ u (nfApp nf2 nA2 nB2 na2) B s') ->
  ∑ f2 a2 na0 A0 B0 s1 s2 S, (u = tApp f2 a2) × (isFixApp f2 = false)
    × normal_derivation Σ (nj_neutral Δ f2 nf2 (tProd na0 A0 B0) S)
    × deep_type Σ Δ A0 nA2 s1
    × deep_type Σ (Δ ,, vass na0 A0) B0 nB2 s2
    × deep_normal Σ Δ a2 na2 A0 nA2 s1.
Proof using Type.
  intro h. dependent induction h; eauto; try congruence.
  injection H as -> -> -> ->.
  do 8 eexists. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.

Lemma neutral_proj_inv {Δ u p2 nr2 nc2 B s'} :
  normal_derivation Σ (nj_neutral Δ u (nfProj p2 nr2 nc2) B s') ->
  ∑ c2 T2 S2, (u = tProj p2 c2) × normal_derivation Σ (nj_neutral Δ c2 nc2 T2 S2).
Proof using Type.
  intro h. dependent induction h; eauto; try congruence.
  injection H as -> -> ->.
  do 3 eexists. split; [reflexivity|eassumption].
Qed.

Lemma neutral_fix_inv {Δ u idx2 nds2 ns2 B s'} :
  normal_derivation Σ (nj_neutral Δ u (nfFix idx2 nds2 ns2) B s') ->
  ∑ mfix2 decl2 args2 A2 s2, (u = mkApps (tFix mfix2 idx2) args2)
    × (nth_error mfix2 idx2 = Some decl2)
    × typing Σ Δ (mkApps (tFix mfix2 idx2) args2) A2
    × typing Σ Δ A2 (tSort s2)
    × normal_derivation Σ (nj_mfix Δ (fix_context mfix2) mfix2 nds2)
    × normal_derivation Σ (nj_spine Δ decl2.(dtype) args2 ns2 A2).
Proof using Type.
  intro h. dependent induction h; eauto; try congruence.
  injection H as -> -> ->.
  do 5 eexists. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.

Lemma neutral_case_rel_inv {Δ u ind npar r ni np2 nctx2 nret2 nbs2 nc2 B s'} :
  inductive_relevance Σ ind = Some Relevant ->
  normal_derivation Σ (nj_neutral Δ u (nfCase ind npar r ni np2 nctx2 nret2 nbs2 nc2 nfNil) B s') ->
  ∑ ci2 p2 c2 brs2 mdecl2 idecl2 ps2 sE2 si2 T2 nE2 Tc2 nTc2,
    (u = tCase ci2 p2 c2 brs2) × (ci2.(ci_ind) = ind) × (ci2.(ci_npar) = npar)
    × (ci2.(ci_relevance) = r) × (ni = normal_instance p2.(puinst))
    × declared_inductive Σ ci2.(ci_ind) mdecl2 idecl2
    × typing Σ Δ (tCase ci2 p2 c2 brs2) (case_result_type ci2 mdecl2 idecl2 p2 p2.(pindices) c2)
    × normal_derivation Σ (nj_spine Δ (idecl2.(ind_type)@[p2.(puinst)]) (p2.(pparams) ++ p2.(pindices)) np2 T2)
    × normal_derivation Σ (nj_context Δ (case_predicate_context ci2.(ci_ind) mdecl2 idecl2 p2) nctx2)
    × normal_derivation Σ (nj_type (Δ ,,, case_predicate_context ci2.(ci_ind) mdecl2 idecl2 p2)
        p2.(preturn) nret2 ps2)
    × normal_derivation Σ (nj_branches Δ ci2 mdecl2 idecl2 p2 0 idecl2.(ind_ctors) brs2 nbs2)
    × normal_derivation Σ (nj_type_whnf Δ
        (mkApps (tInd ci2.(ci_ind) p2.(puinst)) (p2.(pparams) ++ p2.(pindices))) nE2 sE2)
    × normal_derivation Σ (nj_neutral Δ c2 nc2 Tc2 si2)
    × normal_derivation Σ (nj_type Δ Tc2 nTc2 si2)
    × (normal_form_eqb Σ nE2 nTc2 = true).
Proof using Type.
  intros hrel h. dependent induction h; eauto; try congruence.
  injection H as e1 e2 e3 e4 e5 e6 e7 e8 e9. subst.
  do 13 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.

Lemma neutral_case_empty_inv {Δ u ind npar r ni np2 nctx2 nret2 nbs2 nc2 B s'} :
  inductive_relevance Σ ind = Some Irrelevant ->
  normal_derivation Σ (nj_neutral Δ u (nfCase ind npar r ni np2 nctx2 nret2 nbs2 nc2 nfNil) B s') ->
  ∑ ci2 p2 c2 mdecl2 idecl2 ps2 nI2 T2,
    (u = tCase ci2 p2 c2 []) × (ci2.(ci_ind) = ind) × (ci2.(ci_npar) = npar)
    × (ci2.(ci_relevance) = r) × (ni = normal_instance p2.(puinst)) × (nbs2 = nfNil)
    × declared_inductive Σ ci2.(ci_ind) mdecl2 idecl2 × (idecl2.(ind_ctors) = [])
    × typing Σ Δ (tCase ci2 p2 c2 []) (case_result_type ci2 mdecl2 idecl2 p2 p2.(pindices) c2)
    × normal_derivation Σ (nj_spine Δ (idecl2.(ind_type)@[p2.(puinst)]) (p2.(pparams) ++ p2.(pindices)) np2 T2)
    × normal_derivation Σ (nj_context Δ (case_predicate_context ci2.(ci_ind) mdecl2 idecl2 p2) nctx2)
    × normal_derivation Σ (nj_type (Δ ,,, case_predicate_context ci2.(ci_ind) mdecl2 idecl2 p2)
        p2.(preturn) nret2 ps2)
    × normal_derivation Σ (nj_normal Δ c2 nc2
        (mkApps (tInd ci2.(ci_ind) p2.(puinst)) (p2.(pparams) ++ p2.(pindices))) nI2 sSProp).
Proof using Type.
  intros hrel h. dependent induction h; eauto; try congruence.
  injection H as e1 e2 e3 e4 e5 e6 e7 e8 e9. subst.
  do 8 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.

Lemma neutral_case_irrel_inv {Δ u ind npar r ni np2 nctx2 nret2 nbs2 nc2 nl2 nr2 B s'} :
  normal_derivation Σ (nj_neutral Δ u
    (nfCase ind npar r ni np2 nctx2 nret2 nbs2 nc2 (nfCons nl2 (nfCons nr2 nfNil))) B s') ->
  ∑ ci2 p2 c2 brs2 (d2 : irrelevant_case_data Σ Δ ci2 p2 c2 brs2) ps2 nI2 T2,
    (u = tCase ci2 p2 c2 brs2) × (ci2.(ci_ind) = ind) × (ci2.(ci_npar) = npar)
    × (ci2.(ci_relevance) = r) × (ni = normal_instance p2.(puinst))
    × normal_derivation Σ (nj_spine Δ (d2.(ic_idecl).(ind_type)@[p2.(puinst)]) (p2.(pparams) ++ p2.(pindices)) np2 T2)
    × normal_derivation Σ (nj_context Δ
        (case_predicate_context ci2.(ci_ind) d2.(ic_mdecl) d2.(ic_idecl) p2) nctx2)
    × normal_derivation Σ (nj_type (Δ ,,, case_predicate_context ci2.(ci_ind) d2.(ic_mdecl) d2.(ic_idecl) p2)
        p2.(preturn) nret2 ps2)
    × normal_derivation Σ (nj_branches Δ ci2 d2.(ic_mdecl) d2.(ic_idecl) p2 0
        [d2.(ic_cdecl)] [d2.(ic_branch)] nbs2)
    × normal_derivation Σ (nj_normal Δ c2 nc2
        (mkApps (tInd ci2.(ci_ind) p2.(puinst)) (p2.(pparams) ++ d2.(ic_indices))) nI2 sSProp).
Proof using Type.
  intros h. dependent induction h; eauto; try congruence.
  injection H as e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11. subst.
  do 8 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.

(** ** Inversions of neutrality

    The consumers know the right term neutral; its subterms are then neutral
    as the rules of the head demand. *)
Ltac whne_fix_app_absurd :=
  exfalso;
  match goal with et : mkApps (tFix _ _) ?args = _ |- _ =>
    destruct args as [|x args _] using rev_ind; [discriminate et|];
    rw mkApps_app in et; first [discriminate et | injection et; intros; subst]
  end.

Lemma whne_app_inv {Γ f a} : whne Σ Γ (tApp f a) -> isFixApp f = false -> whne Σ Γ f.
Proof using Type.
  intros h hf. unfold whne in h.
  remember (nj_whne Γ (tApp f a)) as j eqn:ej. destruct h; try discriminate ej;
    injection ej; intros; subst.
  all: try (whne_fix_app_absurd; rw /isFixApp head_mkApps in hf; discriminate hf).
  exact h.
Qed.

Lemma whne_proj_inv {Γ p c} : whne Σ Γ (tProj p c) -> whne Σ Γ c.
Proof using Type.
  intro h. unfold whne in h.
  remember (nj_whne Γ (tProj p c)) as j eqn:ej. destruct h; try discriminate ej;
    injection ej; intros; subst.
  all: try whne_fix_app_absurd.
  exact h.
Qed.

Lemma whne_case_rel_inv {Γ ci p c brs} :
  inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  whne Σ Γ (tCase ci p c brs) -> whne Σ Γ c.
Proof using Type.
  intros hr h. unfold whne in h.
  remember (nj_whne Γ (tCase ci p c brs)) as j eqn:ej. destruct h; try discriminate ej;
    injection ej; intros; subst.
  all: try whne_fix_app_absurd.
  - exact h.
  - exfalso. pose proof (ic_relevance d). congruence.
  - exfalso. congruence.
Qed.

Lemma whne_case_blocked {Γ ci p c brs} :
  inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
  whne Σ Γ (tCase ci p c brs) -> blocked_irrelevant_case Σ Γ ci p c brs.
Proof using Type.
  intros hr h. unfold whne in h.
  remember (nj_whne Γ (tCase ci p c brs)) as j eqn:ej. destruct h; try discriminate ej;
    injection ej; intros; subst.
  all: try whne_fix_app_absurd.
  - exfalso. congruence.
  - exact (blocked_singleton _ _ _ _ _ _ d nl nr h1 h2 e).
  - exact (blocked_empty _ _ _ _ _ mdecl idecl indices d e t hr).
Qed.

(** Recover conversion of subjects from equal normal forms. *)
Definition to_conv_prop (j : normalization_judgment) : Type :=
  match j with
  | nj_type Γ A nA s => forall Δ B nB s', mv Γ Δ ->
      deep_type Σ Δ B nB s' -> eqbN nA nB -> spec Γ A B (tSort s)
  | nj_type_whnf Γ A nA s => forall Δ B nB s', mv Γ Δ ->
      deep_type_whnf Σ Δ B nB s' -> eqbN nA nB -> spec Γ A B (tSort s)
  | nj_normal Γ t n A nA s =>
      (forall Δ B nB s', mv Γ Δ ->
        deep_type Σ Δ B nB s' -> eqbN nA nB -> spec Γ A B (tSort s)) ×
      (forall Δ u m B nB s', mv Γ Δ ->
        deep_normal Σ Δ u m B nB s' -> eqbN n m -> spec Γ A B (tSort s) -> spec Γ t u A)
  | nj_normal_whnf Γ t n A nA s =>
      (forall Δ B nB s', mv Γ Δ ->
        deep_type_whnf Σ Δ B nB s' -> eqbN nA nB -> spec Γ A B (tSort s)) ×
      (forall Δ u m B nB s', mv Γ Δ ->
        deep_normal_whnf Σ Δ u m B nB s' -> eqbN n m -> spec Γ A B (tSort s) -> spec Γ t u A)
  | nj_neutral Γ t n A s => forall Δ u m B s', mv Γ Δ ->
      normal_derivation Σ (nj_neutral Δ u m B s') -> eqbN n m ->
      spec Γ t u A × (whne Σ Γ u -> decl_ne Σ Γ t u A)
  | nj_spine Γ T args ns T' => forall Δ T2 args2 ns2 T2' s, mv Γ Δ ->
      typing Σ Γ T (tSort s) ->
      normal_derivation Σ (nj_spine Δ T2 args2 ns2 T2') -> eqbN ns ns2 ->
      spine_rel Γ T args args2 T'
  | nj_context Γ Ξ n => forall Δ Ξ2 n2, mv Γ Δ ->
      normal_derivation Σ (nj_context Δ Ξ2 n2) -> eqbN n n2 ->
      assumption_context Ξ -> wf_local Σ (Γ ,,, Ξ) ->
      mv (Γ ,,, Ξ) (Δ ,,, Ξ2)
  | nj_branches Γ ci mdecl idecl p k ctors brs n => forall Δ p2 brs2 n2, mv Γ Δ ->
      normal_derivation Σ (nj_branches Δ ci mdecl idecl p2 k ctors brs2 n2) -> eqbN n n2 ->
      (forall k' cdecl br, k <= k' -> nth_error ctors (k' - k) = Some cdecl ->
         nth_error brs (k' - k) = Some br ->
         assumption_context (case_branch_type ci.(ci_ind) mdecl idecl p br
                               (case_predicate_term ci mdecl idecl p) k' cdecl).1 ×
         wf_local Σ (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br
                              (case_predicate_term ci mdecl idecl p) k' cdecl).1)) ->
      All2i (fun k' cdecl br => ∑ br2 s,
        let cb := case_branch_type ci.(ci_ind) mdecl idecl p br
                    (case_predicate_term ci mdecl idecl p) k' cdecl in
        let cb2 := case_branch_type ci.(ci_ind) mdecl idecl p2 br2
                    (case_predicate_term ci mdecl idecl p2) k' cdecl in
        (nth_error brs2 (k' - k) = Some br2) ×
        spec (Γ ,,, cb.1) cb.2 cb2.2 (tSort s) ×
        spec (Γ ,,, cb.1) br.(bbody) br2.(bbody) cb.2) k ctors brs
  | nj_mfix Γ Ξ defs n => forall Δ Ξ2 defs2 n2, mv Γ Δ ->
      normal_derivation Σ (nj_mfix Δ Ξ2 defs2 n2) -> eqbN n n2 ->
      All2 (fun d d2 => (∑ s, spec Γ d.(dtype) d2.(dtype) (tSort s))
                        × (d.(rarg) = d2.(rarg))
                        × eq_binder_annot d.(dname) d2.(dname)) defs defs2
      × (#|Ξ| = #|Ξ2| -> mv (Γ ,,, Ξ) (Δ ,,, Ξ2) ->
         All2 (fun d d2 => spec (Γ ,,, Ξ) d.(dbody) d2.(dbody) (lift0 #|Ξ| d.(dtype)))
           defs defs2)
  | _ => unit
  end.

Lemma normal_derivation_to_conv j (h : normal_derivation Σ j) : to_conv_prop j.
Proof using wfΣ gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs.
  induction h; cbn [to_conv_prop]; try exact tt.
  - (* dn_type_red *)
    intros Δ B nB s' hm hB e. unfold deep_type in hB. depelim hB.
    depelim h1. depelim hB1.
    pose proof (ih := IHh2 _ _ _ _ hm hB2 e).
    pose proof (cB := spec_sort_retype (spec_sym (mv_spec hm c0)) (spec_typed gaps ih).2).
    exact (spec_trans gaps c (spec_trans gaps ih cB)).
  - (* dn_type_sort *)
    intros Δ B nB s' hm hB en. unfold deep_type_whnf in hB. depelim hB; try nf_discr.
    2: neutral_absurd.
    cbn in en. apply normal_sort_eqb_spec in en.
    exact (cumulSpec_sort_eq_at_type Γ _ _ t _ _ eq_refl (inversion_Sort_wf t0) en).
  - (* dn_type_prod *)
    intros Δ B2 nB2 s' hm hB en. unfold deep_type_whnf in hB. depelim hB; try nf_discr.
    2: neutral_absurd.
    cbn [to_conv_prop] in IHh1, IHh2.
    cbn in en. move/andP: en => [/andP [er eA] eB].
    pose proof (er' := eqb_relevance er).
    pose proof (cA := IHh1 _ _ _ _ hm hB1 eA).
    destruct (prod_inv t) as [t1 [t2 [hj hB']]].
    pose proof (hA := lift_vass_s_typing hj).
    pose proof (w := typing_wf_local hB').
    pose proof (hm' := ctx_move_vass hm w er' cA (spec_typed gaps cA).2).
    pose proof (cB := IHh2 _ _ _ _ hm' hB2 eB).
    pose proof (cA' := spec_sort_retype cA hA).
    pose proof (cB' := spec_sort_retype cB hB').
    pose proof (c := cumul_Prod typing Σ Γ Conv na na0 A A0 B B0 t1 t2 er' hj cA' cB').
    exact (spec_sort_retype c t).
  - (* dn_type_ind *)
    intros Δ B nB s' hm hB en. unfold deep_type_whnf in hB. cbn [to_conv_prop] in IHh.
    depelim hB; try nf_discr; try neutral_absurd.
    cbn in en. move/andP: en => [/andP [ei eu] ens]. apply eqb_eq in ei. subst i0.
    destruct (declared_inductive_uniq d d0) as [<- <-].
    apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
    pose proof (ch := ind_head_conv d t (mv_typing hm t0) eu).
    destruct (validity_sort_full (spec_typed gaps ch).1) as [sI hI].
    pose proof (sr := IHh _ _ _ _ _ _ hm hI hB ens).
    pose proof (cc := spine_rel_mkApps sr _ _ ch).
    exact (conv_retype_sort_eqb (typing_wf_local t)
      (typing_wf_sort wfΣ t)
      (typing_wf_sort wfΣ (spec_typed gaps cc).1) e cc).
  - (* dn_type_neutral *)
    intros Δ B nB s'0 hm hB en. unfold deep_type_whnf in hB. cbn [to_conv_prop] in IHh2.
    depelim hB; try neutral_absurd.
    pose proof (cc := (IHh2 _ _ _ _ _ hm hB2 en).1).
    exact (conv_retype_sort_eqb (typing_wf_local t)
      (typing_wf_sort wfΣ t)
      (typing_wf_sort wfΣ (spec_typed gaps cc).1) e cc).
  - (* dn_normal_irrel *)
    split.
    { cbn [to_conv_prop] in IHh. exact IHh. }
    intros Δ u m B nB s' hm hu en cAB. unfold deep_normal in hu.
    pose proof (hA := deep_type_typing _ _ _ _ _ h).
    cbn [to_conv_prop] in IHh.
    depelim hu.
    + apply cumul_PI.
      * exact t0.
      * exact (typing_retype (mv_typing hm t2) hA (spec_sym cAB)).
      * exists sSProp. split; [exact hA|reflexivity].
    + exfalso.
      destruct m; cbn in en; try discriminate en.
      exact (normal_derivation_proof_sound Σ _ hu3 _ eq_refl).
  - (* dn_normal_red *)
    cbn [to_conv_prop] in IHh3.
    pose proof h1 as h1'. depelim h1'. pose proof h2 as h2'. depelim h2'.
    split.
    { intros Δ B nB s' hm hB eA. unfold deep_type in hB. depelim hB. depelim hB1.
      pose proof (ih := IHh3.1 _ _ _ _ hm hB2 eA).
      pose proof (cB := spec_sort_retype (spec_sym (mv_spec hm c1)) (spec_typed gaps ih).2).
      exact (spec_trans gaps c (spec_trans gaps ih cB)). }
    intros Δ u m B nB s' hm hu en cAB. unfold deep_normal in hu.
    depelim hu.
    + exfalso.
      destruct n; cbn in en; try discriminate en.
      exact (normal_derivation_proof_sound Σ _ h3 _ eq_refl).
    + depelim hu1. depelim hu2.
      pose proof (cBB' := spec_sort_retype (mv_spec hm c1) (spec_typed gaps cAB).2).
      pose proof (cA'B' := spec_trans gaps (spec_sym c) (spec_trans gaps cAB cBB')).
      pose proof (ih := IHh3.2 _ _ _ _ _ _ hm hu3 en cA'B').
      pose proof (cu := spec_retype (mv_spec hm c2) t2 (spec_sym cA'B')).
      pose proof (ctu := spec_trans gaps c0 (spec_trans gaps ih (spec_sym cu))).
      exact (spec_retype ctu t0 (spec_sym c)).
  - (* dn_normal_sort *)
    cbn [to_conv_prop] in IHh.
    split; [exact IHh|].
    intros Δ u m B nB s' hm hu en cAB. unfold deep_normal_whnf in hu.
    depelim hu; try nf_discr; try neutral_absurd.
    cbn in en. apply normal_sort_eqb_spec in en.
    exact (cumulSpec_sort_eq_at_type Γ _ _ t _ _ eq_refl (inversion_Sort_wf t0) en).
  - (* dn_normal_prod *)
    cbn [to_conv_prop] in IHh1, IHh2, IHh3.
    split; [exact IHh1|].
    intros Δ u m B2 nB2 s' hm hu en cAB. unfold deep_normal_whnf in hu.
    depelim hu; try nf_discr; try neutral_absurd.
    cbn in en. move/andP: en => [/andP [er eA'] eB].
    pose proof (er' := eqb_relevance er).
    pose proof (cA := IHh2 _ _ _ _ hm hu2 eA').
    destruct (prod_inv t) as [t1' [t2' [hj hB']]].
    pose proof (hA := lift_vass_s_typing hj).
    pose proof (w := typing_wf_local hB').
    pose proof (hm' := ctx_move_vass hm w er' cA (spec_typed gaps cA).2).
    pose proof (cB := IHh3 _ _ _ _ hm' hu3 eB).
    pose proof (cA' := spec_sort_retype cA hA).
    pose proof (cB' := spec_sort_retype cB hB').
    pose proof (c := cumul_Prod typing Σ Γ Conv na na0 A A0 B B0 t1' t2' er' hj cA' cB').
    exact (spec_sort_retype c t).
  - (* dn_normal_fun *)
    cbn [to_conv_prop] in IHh1, IHh2, IHh3.
    assert (hty : forall Δ B0 nB0 s', mv Γ Δ -> deep_type_whnf Σ Δ B0 nB0 s' ->
      normal_form_eqb Σ (nfProd (binder_relevance na) nA nB) nB0 = true ->
      spec Γ (tProd na A B) B0 (tSort S)).
    { intros Δ B3 nB3 s' hm hB en. unfold deep_type_whnf in hB. depelim hB; try nf_discr.
      2: neutral_absurd.
      cbn in en. move/andP: en => [/andP [er eA] eB].
      pose proof (er' := eqb_relevance er).
      pose proof (cA := IHh1 _ _ _ _ hm hB1 eA).
      destruct (prod_inv t0) as [u1 [u2 [hj hB']]].
      pose proof (hA := lift_vass_s_typing hj).
      pose proof (w := typing_wf_local hB').
      pose proof (hm' := ctx_move_vass hm w er' cA (spec_typed gaps cA).2).
      pose proof (cB := IHh2 _ _ _ _ hm' hB2 eB).
      pose proof (cA' := spec_sort_retype cA hA).
      pose proof (cB' := spec_sort_retype cB hB').
      pose proof (c := cumul_Prod typing Σ Γ Conv na na0 A A0 B B0 u1 u2 er' hj cA' cB').
      exact (spec_sort_retype c t0). }
    split; [exact hty|].
    intros Δ u m B2 nB2 s' hm hu en cAB. unfold deep_normal_whnf in hu.
    depelim hu; try nf_discr; try neutral_absurd.
    cbn in en. move/andP: en => [/andP [/andP [er eA'] eB] ef].
    pose proof (er' := eqb_relevance er).
    pose proof (cA := IHh1 _ _ _ _ hm hu1 eA').
    pose proof (w := typing_wf_local (deep_type_typing _ _ _ _ _ h2)).
    pose proof (hm' := ctx_move_vass hm w er' cA (spec_typed gaps cA).2).
    pose proof (cB := IHh2 _ _ _ _ hm' hu2 eB).
    pose proof (cbody := IHh3.2 _ _ _ _ _ _ hm' hu3 ef cB).
    pose proof (hut := typing_retype (mv_typing hm t1) t0 (spec_sym cAB)).
    destruct (prod_inv t0) as [s1' [s2' [hj _]]].
    exact (cumul_η_fun typing Σ Γ Conv na f u A B (lift_vass_s_vass hj) t hut cbody).
  - (* dn_normal_ind *)
    cbn [to_conv_prop] in IHh1, IHh2.
    split; [exact IHh1|].
    intros Δ u2 m B nB s' hm hu en cAB. unfold deep_normal_whnf in hu.
    depelim hu; try nf_discr; try neutral_absurd.
    cbn in en. move/andP: en => [/andP [ei eu] ens]. apply eqb_eq in ei. subst i0.
    destruct (declared_inductive_uniq d d0) as [<- <-].
    apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
    pose proof (ch := ind_head_conv d t (mv_typing hm t0) eu).
    destruct (validity_sort_full (spec_typed gaps ch).1) as [sI hI].
    pose proof (sr := IHh2 _ _ _ _ _ _ hm hI hu2 ens).
    pose proof (cc := spine_rel_mkApps sr _ _ ch).
    exact (conv_retype_sort_eqb (typing_wf_local t)
      (typing_wf_sort wfΣ t)
      (typing_wf_sort wfΣ (spec_typed gaps cc).1) e cc).
  - (* dn_normal_construct *)
    cbn [to_conv_prop] in IHh1, IHh2, IHh3.
    split; [exact IHh1|].
    intros Δ u2 m B nB s' hm hu en cAB. unfold deep_normal_whnf in hu.
    depelim hu; try nf_discr; try neutral_absurd.
    + cbn in en. move/andP: en => [/andP [/andP [ei ek] eu] ens].
      apply eqb_eq in ei. apply eqb_eq in ek. subst i0 k0.
      destruct (declared_constructor_uniq d d0) as [<- [<- <-]].
      apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
      pose proof (ch := ctor_head_conv d t (mv_typing hm t0) eu).
      destruct (validity_sort_full (spec_typed gaps ch).1) as [sC hC].
      pose proof (sr := IHh2 _ _ _ _ _ _ hm hC hu2 ens).
      pose proof (cT := spine_rel_mkApps sr _ _ ch).
      pose proof (wfΓ := typing_wf_local t).
      pose proof (h3' := h3). unfold deep_type in h3'. depelim h3'. depelim h3'1.
      pose proof (cET' := IHh1 _ _ _ _ (ctx_move_refl wfΓ) h3'2 e0).
      pose proof (hE := normal_derivation_type_sorting Σ _ h1). cbn in hE.
      exact (spec_retype (spec_retype cT (spec_typed gaps c).2 c)
        hE (spec_sym cET')).
    + exfalso. cbn in en. move/andP: en => [/andP [/andP [ei ek] _] _].
      apply eqb_eq in ei. apply eqb_eq in ek. subst i k.
      destruct d0 as [d0 [hp _]].
      destruct (declared_constructor_uniq d d0) as [<- [<- <-]].
      rw e in hp. destruct (proj_arg p); discriminate hp.
  - (* dn_normal_record *)
    cbn [to_conv_prop] in IHh1, IHh2.
    split; [exact IHh1|].
    intros Δ u2 m B nB s' hm hu en cAB. unfold deep_normal_whnf in hu.
    depelim hu; try nf_discr; try neutral_absurd.
    + exfalso. cbn in en. move/andP: en => [/andP [/andP [ei ek] _] _].
      apply eqb_eq in ei. apply eqb_eq in ek. subst i k.
      destruct d as [dc [hp _]].
      destruct (declared_constructor_uniq dc d0) as [<- [<- <-]].
      rw e in hp. destruct (proj_arg p); discriminate hp.
    + cbn in en. move/andP: en => [/andP [/andP [ei _] eu] ens].
      apply eqb_eq in ei.
      apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
      pose proof (dc0 := proj1 d0). rw -ei in dc0 t2 hu2.
      destruct (declared_constructor_uniq (proj1 d) dc0) as [<- [<- <-]].
      pose proof (hlen := record_npars (wfΣ := wfΣ) hIndLF hCtorLF d (mapi_length _ _) h2 (fun _ _ _ => mkApps_ind_not_prod)).
      pose proof (gv := validity_global_of (wfΣ := wfΣ)).
      destruct (PCUICIndSpine.ind_spine_inversion gv Γ _ u args mdecl idecl t (proj1 (proj1 d)) t0) as [hcu _].
      pose proof (hctor := type_Construct Σ Γ p.(proj_ind) 0 u mdecl idecl cdecl (typing_wf_local t0) (proj1 d) hcu).
      destruct (validity_sort_full hctor) as [sC hC].
      pose proof (srp := IHh2 _ _ _ _ _ _ hm hC hu2 ens).
      destruct (hCtorParams Γ p mdecl idecl cdecl pdecl u args t d hlen t0) as [ptys [T [hpar hargs]]].
      pose proof (hfields := hRecordProjs Γ p mdecl idecl cdecl pdecl u args t ptys T d hlen t0 hpar).
      pose proof (sp := PCUICRecordEta.prod_telescope_app hpar hfields).
      pose proof (all3 := spine_rel_rigid_telescope srp (ctor_type_rigid (wfΣ := wfΣ) hIndLF hCtorLF (proj1 d)) _ _ sp).
      pose proof (hlp := All2_length hargs).
      pose proof (hlen0 := record_npars (wfΣ := wfΣ) hIndLF hCtorLF d (mapi_length _ _) hu2 (fun _ _ _ => mkApps_ind_not_prod)).
      pose proof (projs3 := All3_app_r (l1 := args) (m1 := args0) (n1 := ptys) ltac:(lia) ltac:(lia) all3).
      pose proof (hIT := normal_derivation_type_sorting Σ _ h1). cbn in hIT.
      rw -ei in cAB.
      pose proof (u2r := typing_retype (mv_typing hm t2) hIT (spec_sym cAB)).
      eapply cumul_η_record; [exact d|exact t0|exact u2r|].
      eapply (PCUICAlgoConvRecord.cumulSpec_mkApps_telescope (wfΣ := wfΣ)) with (sp := sp).
      * exact hctor.
      * apply All2_app.
        -- eapply All2_impl; [exact hargs|]. intros ? ? h _. exact h.
        -- exact (PCUICRecordEta.type_projections (wfΣ := wfΣ) d hlen t0).
      * apply PCUICAlgoConvRecord.All3_app_intro.
        -- clear -hargs. induction hargs; constructor; auto. now apply cumul_Refl.
        -- exact projs3.
      * apply cumul_Refl. exact hctor.
  - (* dn_normal_cofix *)
    cbn [to_conv_prop] in IHh1, IHh2, IHh3, IHh4.
    split; [exact IHh1|].
    intros Δ u2 m B nB s' hm hu en cAB. unfold deep_normal_whnf in hu.
    depelim hu; try nf_discr; try neutral_absurd.
    cbn in en. move/andP: en => [/andP [ei ends] ens]. apply eqb_eq in ei. subst idx0.
    destruct (IHh2 _ _ _ _ hm hu2 ends) as [htys hbods].
    destruct (PCUICCongrRight.typing_spine_inv t) as [S1 [hc1 _]].
    destruct (PCUICCongrRight.typing_spine_inv (mv_typing hm t0)) as [S2 [hc2 _]].
    destruct (inversion_CoFix_data hc1) as [wfΓ [g1 [tys1 [bods1 wf1]]]].
    destruct (inversion_CoFix_data hc2) as [_ [g2 [tys2 [bods2 wf2]]]].
    destruct (nth_error_all e bods1) as [hb _]. cbn in hb.
    pose proof (cm := mfix_conv_assemble hm (typing_wf_local hb) htys hbods).
    pose proof (hC := cumul_CoFix typing Σ Γ Conv mfix mfix0 idx decl e wfΓ g1 g2 tys1 bods1 tys2 bods2 wf1 wf2 cm).
    destruct (nth_error_all e tys1) as (_ & sd & hd & _). cbn in hd.
    pose proof (sr := IHh3 _ _ _ _ _ _ hm hd hu3 ens).
    pose proof (cT := spine_rel_mkApps sr _ _ hC).
    pose proof (h4' := h4). unfold deep_type in h4'. depelim h4'. depelim h4'1.
    pose proof (cET' := IHh1 _ _ _ _ (ctx_move_refl wfΓ) h4'2 e1).
    pose proof (hE := normal_derivation_type_sorting Σ _ h1). cbn in hE.
    exact (spec_retype (spec_retype cT (spec_typed gaps c).2 c)
      hE (spec_sym cET')).
  - (* dn_normal_neutral *)
    split.
    { cbn [to_conv_prop] in IHh1. exact IHh1. }
    intros Δ u m B nB s'0 hm hu en cAB. unfold deep_normal_whnf in hu.
    cbn [to_conv_prop] in IHh1, IHh2, IHh3.
    depelim hu; try nf_discr; try neutral_absurd.
    pose proof (ih := IHh2 _ _ _ _ _ hm hu2 en).
    pose proof (wfΓ := typing_wf_local t0).
    pose proof (h3' := h3). unfold deep_type in h3'. depelim h3'. depelim h3'1.
    pose proof (cAA'' := IHh1 _ _ _ _ (ctx_move_refl wfΓ) h3'2 e0).
    pose proof (hA := normal_derivation_type_sorting Σ _ h1). cbn in hA.
    exact (spec_retype (spec_retype ih.1 (spec_typed gaps c).2 c)
      hA (spec_sym cAA'')).
  - (* dn_spine_nil *)
    intros Δ T2 args2 ns2 T2' s hm hT hr e.
    destruct args2 as [|a2 args2'].
    + constructor.
    + exfalso. destruct (spine_cons_inv hr) as (n & ns0 & na & A & nA & s1 & B & nB & s2 & ens & _).
      rw ens in e. cbn in e. discriminate e.
  - (* dn_spine_cons *)
    cbn [to_conv_prop] in IHh1, IHh3.
    intros Δ T2 args2 ns2 T2' s0 hm hT hr en.
    remember (nj_spine Δ T2 args2 ns2 T2') as j eqn:ej.
    revert T2 args2 ns2 T2' ej en.
    induction hr; intros T2 args2 ns2 T2' ej en; noconf ej.
    + nf_discr.
    + cbn in en. move/andP: en => [/andP [/andP [/andP [_ eA] _] ea] ens].
      pose proof (cA := IHh1.1 _ _ _ _ hm (deep_normal_boundary _ _ _ _ _ _ _ hr1) eA).
      pose proof (ca := IHh1.2 _ _ _ _ _ _ hm hr1 ea cA).
      destruct (prod_inv hT) as [sA [sB [hj hB]]].
      pose proof (hBa := PCUICSubstitution.substitution0 hB (normal_derivation_source_typing _ h1)).
      cbn in hBa.
      pose proof (sr := IHh3 _ _ _ _ _ _ hm hBa hr3 ens).
      exact (sr_cons Γ na A B a a0 args args0 T s0 hT ca sr).
    + exact (IHhr _ _ _ _ eq_refl en).
    + exact (IHhr2 _ _ _ _ eq_refl en).
  - (* dn_spine_let *)
    intros Δ T2 args2 ns2 T2' s hm hT hr en. cbn [to_conv_prop] in IHh.
    pose proof (c := zeta_type_conv hT).
    exact (sr_let Γ na b B T s args args2 T' hT (IHh _ _ _ _ _ _ hm (spec_typed gaps c).2 hr en)).
  - (* dn_spine_step *)
    intros Δ T2 args2 ns2 T2' sR hm hT hr en. cbn [to_conv_prop] in IHh2.
    exact (sr_step Γ T U s args args2 T' t h1 c
      (IHh2 _ _ _ _ _ _ hm (spec_typed gaps c).2 hr en)).
  - (* dn_neutral_rel *)
    intros Δ u m B s' hm hu en.
    destruct m; try nf_discr. cbn in en. apply Nat.eqb_eq in en. subst.
    rw (neutral_rel_inv hu).
    pose proof (hr := type_Rel Σ Γ index decl (typing_wf_local t) e).
    split; [exact (spec_refl hr)|intros _; exact (dne_Rel Σ Γ _ _ hr)].
  - (* dn_neutral_const *)
    intros Δ u' m B s' hm hu en.
    destruct m; try nf_discr. cbn in en. move/andP: en => [ec ei]. apply eqb_eq in ec. subst.
    destruct (neutral_const_inv hu) as [u2 [A0 [-> [-> ht2]]]].
    apply PCUICNormalHeadSound.normal_instance_eqb_spec in ei.
    pose proof (dn := decl_ne_const_at_type t (mv_typing hm ht2) ei).
    split; [exact (decl_ne_sound dn)|intros _; exact dn].
  - (* dn_neutral_app *)
    intros Δ u m B0 s' hm hu en. cbn [to_conv_prop] in IHh2, IHh3, IHh4, IHh5.
    destruct m; try nf_discr.
    destruct (neutral_app_inv hu)
      as [f2 [a2 [na0 [A0 [B2 [s1' [s2' [S' [-> [hfix2 [hf2 [hA0 [hB2 ha2]]]]]]]]]]]]].
    cbn in en. move/andP: en => [/andP [/andP [ef eA] eB] ea].
    destruct (IHh2 _ _ _ _ _ hm hf2 ef) as [cf2 dnf].
    pose proof (cA := IHh3 _ _ _ _ hm hA0 eA).
    pose proof (ca := IHh5.2 _ _ _ _ _ _ hm ha2 ea cA).
    destruct (validity_sort_full (normal_derivation_source_typing _ h2)) as [sP hP].
    split.
    + exact (cumul_App typing Σ Γ Conv f f2 a a2 na A B sP hP cf2 ca).
    + intro wu. exact (dne_App Σ Γ f f2 a a2 na A B sP hP (dnf (whne_app_inv wu hfix2)) ca h1 wu).
  - (* dn_neutral_proj *)
    intros Δ u2 m B0 s' hm hu en. cbn [to_conv_prop] in IHh4.
    destruct m; try nf_discr.
    destruct (neutral_proj_inv hu) as [c2 [T2 [S2 [-> hc2]]]].
    cbn in en. move/andP: en => [/andP [ep _] enc].
    apply eqb_eq in ep. subst projection.
    destruct (IHh4 _ _ _ _ _ hm hc2 enc) as [cc dnc].
    pose proof (hT := deep_type_typing _ _ _ _ _ h3).
    split.
    + exact (cumul_Proj typing Σ Γ Conv p c c2 u mdecl idecl cdecl pdecl args sf d e hT cc).
    + intro wu. exact (dne_Proj Σ Γ p c c2 u mdecl idecl cdecl pdecl args sf d e hT (dnc (whne_proj_inv wu))).
  - (* dn_neutral_case *)
    intros Δ u m B0 s'0 hm hu en.
    cbn [to_conv_prop] in IHh2, IHh3, IHh4, IHh5, IHh6, IHh7, IHh8.
    destruct m as [| | | | | | | | |ind npar r ni np2 nctx2 nret2 nbs2 nc2 ts2| | | | | | | | | | |]; try nf_discr.
    cbn in en.
    move/andP: en => [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [ei enp] er] eu] epar] ectx] eret] ebrs] ec] ets].
    destruct ts2; try discriminate ets.
    apply eqb_eq in ei. apply eqb_eq in enp. apply eqb_eq in er. subst ind npar r.
    destruct (neutral_case_rel_inv e hu)
      as [ci2 [p2 [c2 [brs2 [mdecl2 [idecl2 [ps2 [sE2 [si2 [T2 [nE2 [Tc2 [nTc2
          [-> [eci [enpar [erel [eni [d2 [t2 [hsp2 [hctx2 [hret2 [hbr2 [hE2 [hc2 [hTc2 eE2]]]]]]]]]]]]]]]]]]]]]]]]]]].
    destruct ci as [ind npar r], ci2 as [ind2 npar2 r2]; cbn in *. subst ind2 npar2 r2.
    set (ci := {| ci_ind := ind; ci_npar := npar; ci_relevance := r |}) in *.
    subst ni. apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
    destruct (declared_inductive_uniq d d2) as [<- <-].
    pose proof (w := typing_wf_local t).
    destruct (PCUICIotaTyping.inversion_Case t)
      as [indI [psI [mdI [idI [dI [hretI [hcI [cscI [cbtI _]]]]]]]]].
    destruct (declared_inductive_uniq d dI) as [<- <-].
    pose proof (t2' := mv_typing hm t2).
    destruct (PCUICIotaTyping.inversion_Case t2')
      as [indI2 [psI2 [mdI2 [idI2 [dI2 [hretI2 [hcI2 [cscI2 [cbtI2 _]]]]]]]]].
    destruct (declared_inductive_uniq d dI2) as [<- <-].
    pose proof cscI as [_ _ consI _ epctx _ _ indinstI _ _ eidx].
    pose proof cscI2 as [_ _ consI2 _ epctx2 _ _ _ _ _ eidx2].
    cbn in eidx, eidx2. subst indI indI2.
    (* the parameters and indices, compared down the DECLARED telescope *)
    destruct (validity_sort_full (type_Ind Σ Γ ind p.(puinst) mdecl idecl w d consI)) as [sI hI].
    pose proof (srp := IHh2 _ _ _ _ _ _ hm hI hsp2 epar).
    assert (hassT : assumption_context
                      ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)]))
      by exact (PCUICChainProdInj.assumption_context_subst_instance _ _ (hIndLF _ _ _ d)).
    assert (hlenw : #|p.(pparams) ++ p.(pindices)|
                    = #|(ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)]|).
    { pose proof (hl := ctx_inst_length indinstI).
      rw context_assumptions_rev (assumption_context_len hassT) in hl. exact hl. }
    destruct (PCUICWeakeningEnvTyp.on_declared_inductive d) as [onmindI oibI].
    rw oibI.(ind_arity_eq) !subst_instance_it_mkProd_or_LetIn
       -it_mkProd_or_LetIn_app in srp.
    rw PCUICUnivSubstitutionConv.subst_instance_app_ctx in hassT, hlenw.
    pose proof (hpars := spine_rel_walk' hassT srp hlenw).
    rw -PCUICUnivSubstitutionConv.subst_instance_app_ctx in hpars.
    (* the predicate *)
    pose proof (wfP := typing_wf_local hretI).
    pose proof (hmP := IHh3 _ _ _ hm hctx2 ectx (case_predctx_assumption (ci := ci) d epctx) wfP).
    pose proof (cret := spec_sort_retype (IHh4 _ _ _ _ hmP hret2 eret) hretI).
    pose proof (ctxeq := alpha_eq_trans _ _ _ epctx (PCUICChainProdInj.eq_context_upto_names_sym epctx2)).
    pose proof (epc := case_predicate_context_eq epctx).
    assert (cpred : cumul_predicate (fun Δ t v A => spec Δ t v A) (compare_universe Σ Conv)
                      Γ p p2 (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)])) psI).
    { unfold cumul_predicate. split; [exact hpars|split; [exact eu|split; [exact ctxeq|]]].
      rw -epc. exact cret. }
    (* the branches *)
    pose proof cbtI as [_ brty]. pose proof cbtI2 as [_ brty2].
    assert (hf : forall k' cdecl br, 0 <= k' -> nth_error (ind_ctors idecl) (k' - 0) = Some cdecl ->
              nth_error brs (k' - 0) = Some br ->
              assumption_context (case_branch_type ci.(ci_ind) mdecl idecl p br
                                    (case_predicate_term ci mdecl idecl p) k' cdecl).1 ×
              wf_local Σ (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br
                                   (case_predicate_term ci mdecl idecl p) k' cdecl).1)).
    { intros k' cd b _ hc hb. rw Nat.sub_0_r in hc, hb.
      pose proof (x1 := All2i_nth_error brty hc hb). cbn in x1. destruct x1 as [eb [wfb _]].
      split; [exact (case_branch_ctx_assumption (ci := ci) (conj d hc) eb)|exact wfb]. }
    pose proof (tl := IHh5 _ _ _ _ hm hbr2 ebrs hf).
    destruct (branches_to_cumul (Γ := Γ) (ci := ci) (mdecl := mdecl) (idecl := idecl) (p := p) (p2 := p2) 0 _ brs brs2 tl
                (All2i_impl brty (fun _ _ _ x => x.1)) (All2i_impl brty2 (fun _ _ _ x => x.1)))
      as [typs cbrs].
    (* the scrutinee, at the syntactic type *)
    pose proof (dc := IHh7 _ _ _ _ _ hm hc2 ec).
    pose proof (h8' := h8). unfold deep_type in h8'. depelim h8'. depelim h8'1.
    pose proof (cETc'' := IHh6 _ _ _ _ (ctx_move_refl w) h8'2 e0).
    pose proof (hE := normal_derivation_type_sorting Σ _ h6). cbn in hE.
    pose proof (cc := spec_retype (spec_retype dc.1 (spec_typed gaps c0).2 c0)
      hE (spec_sym cETc'')).
    (* relevance *)
    destruct (PCUICNormalCaseRelevance.case_inductive_relevance (ci := ci) Relevant d w cscI e) as [sr1 [hr1 rr1]].
    destruct (PCUICNormalCaseRelevance.case_inductive_relevance (ci := ci) Relevant d w cscI2 e) as [sr2 [hr2 rr2]].
    split.
    + exact (cumul_Case typing Σ Γ Conv ci p p2 psI psI2 c c2 brs brs2 typs _ _ mdecl idecl
               d hretI cscI cbtI hretI2 cscI2 cbtI2 cpred cc cbrs).
    + intro wu. pose proof (wc2 := whne_case_rel_inv (ci := ci) e wu).
      pose proof (dcE := dne_conv Σ Γ _ _ _ _ _
        (dne_conv Σ Γ _ _ _ _ _ (dc.2 wc2) (spec_typed gaps c0).2 c0)
        hE (spec_sym cETc'')).
      exact (dne_Case_rel Σ Γ ci p p2 psI psI2 c c2 brs brs2 typs _ _ mdecl idecl
               d hretI cscI cbtI hretI2 cscI2 cbtI2 (sr1; (hr1, rr1)) (sr2; (hr2, rr2)) cpred dcE cbrs).
  - (* dn_neutral_case_irrel *)
    intros Δ u m B0 s'0 hm hu en.
    cbn [to_conv_prop] in IHh3, IHh4, IHh5, IHh6, IHh7.
    pose proof (bl1 := blocked_singleton Σ Γ ci p c brs d nl nr h1 h2 e).
    clear IHh1 IHh2 h1 h2 e.
    destruct m as [| | | | | | | | |ind npar r ni np2 nctx2 nret2 nbs2 nc2 ts2| | | | | | | | | | |]; try nf_discr.
    cbn in en.
    move/andP: en => [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [ei enp] er] eu] epar] ectx] eret] enbs] ec] ets].
    destruct (nf_two_shape ets) as [nl2 [nr2 ->]].
    apply eqb_eq in ei. apply eqb_eq in enp. apply eqb_eq in er. subst ind npar r.
    destruct (neutral_case_irrel_inv hu)
      as [ci2 [p2 [c2 [brs2 [d2 [ps2 [nI2 [T2
          [-> [eci [enpar [erel [eni [hsp2 [hctx2 [hret2 [hbr2 hc2]]]]]]]]]]]]]]]]].
    clear ets.
    destruct ci as [ind npar r], ci2 as [ind2 npar2 r2]; cbn in eci, enpar, erel. subst ind2 npar2 r2.
    set (ci := {| ci_ind := ind; ci_npar := npar; ci_relevance := r |}) in *.
    subst ni. apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
    destruct d as [mdecl idecl cdecl indices br sd d erel0 z1 z2 z3 ectors ebrs t z4 z5 z6 eidx].
    destruct d2 as [mdecl2 idecl2 cdecl2 indices2 br2 sd2 d2 y0 y1 y2 y3 ectors2 ebrs2 t2 y4 y5 y6 eidx2].
    cbn [ic_mdecl ic_idecl ic_cdecl ic_indices ic_branch ic_sort] in *.
    subst brs brs2 indices indices2.
    destruct (declared_inductive_uniq d d2) as [<- <-].
    rw ectors in ectors2. injection ectors2 as <-.
    pose proof (w := typing_wf_local t).
    destruct (PCUICIotaTyping.inversion_Case t)
      as [indI [psI [mdI [idI [dI [hretI [hcI [cscI [cbtI _]]]]]]]]].
    destruct (declared_inductive_uniq d dI) as [<- <-].
    pose proof (t2' := mv_typing hm t2).
    destruct (PCUICIotaTyping.inversion_Case t2')
      as [indI2 [psI2 [mdI2 [idI2 [dI2 [hretI2 [hcI2 [cscI2 [cbtI2 _]]]]]]]]].
    destruct (declared_inductive_uniq d dI2) as [<- <-].
    pose proof cscI as [_ _ consI _ epctx _ _ indinstI _ _ eidx].
    pose proof cscI2 as [_ _ consI2 _ epctx2 _ _ _ _ _ eidx2].
    cbn in eidx, eidx2. subst indI indI2.
    (* the parameters and indices, compared down the DECLARED telescope *)
    destruct (validity_sort_full (type_Ind Σ Γ ind p.(puinst) mdecl idecl w d consI)) as [sI hI].
    pose proof (srp := IHh3 _ _ _ _ _ _ hm hI hsp2 epar).
    assert (hassT : assumption_context
                      ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)]))
      by exact (PCUICChainProdInj.assumption_context_subst_instance _ _ (hIndLF _ _ _ d)).
    assert (hlenw : #|p.(pparams) ++ p.(pindices)|
                    = #|(ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)]|).
    { pose proof (hl := ctx_inst_length indinstI).
      rw context_assumptions_rev (assumption_context_len hassT) in hl. exact hl. }
    destruct (PCUICWeakeningEnvTyp.on_declared_inductive d) as [onmindI oibI].
    rw oibI.(ind_arity_eq) !subst_instance_it_mkProd_or_LetIn
       -it_mkProd_or_LetIn_app in srp.
    rw PCUICUnivSubstitutionConv.subst_instance_app_ctx in hassT, hlenw.
    pose proof (hpars := spine_rel_walk' hassT srp hlenw).
    rw -PCUICUnivSubstitutionConv.subst_instance_app_ctx in hpars.
    (* the predicate *)
    pose proof (wfP := typing_wf_local hretI).
    pose proof (hmP := IHh4 _ _ _ hm hctx2 ectx (case_predctx_assumption (ci := ci) d epctx) wfP).
    pose proof (cret := spec_sort_retype (IHh5 _ _ _ _ hmP hret2 eret) hretI).
    pose proof (ctxeq := alpha_eq_trans _ _ _ epctx (PCUICChainProdInj.eq_context_upto_names_sym epctx2)).
    pose proof (epc := case_predicate_context_eq epctx).
    assert (cpred : cumul_predicate (fun Δ t v A => spec Δ t v A) (compare_universe Σ Conv)
                      Γ p p2 (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)])) psI).
    { unfold cumul_predicate. split; [exact hpars|split; [exact eu|split; [exact ctxeq|]]].
      rw -epc. exact cret. }
    (* the branches *)
    pose proof cbtI as [_ brty]. pose proof cbtI2 as [_ brty2].
    rw ectors in brty brty2.
    assert (hf : forall k' cd b, 0 <= k' -> nth_error [cdecl] (k' - 0) = Some cd ->
              nth_error [br] (k' - 0) = Some b ->
              assumption_context (case_branch_type ci.(ci_ind) mdecl idecl p b
                                    (case_predicate_term ci mdecl idecl p) k' cd).1 ×
              wf_local Σ (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p b
                                   (case_predicate_term ci mdecl idecl p) k' cd).1)).
    { intros k' cd b _ hc hb. rw Nat.sub_0_r in hc, hb.
      pose proof (x1 := All2i_nth_error brty hc hb). cbn in x1. destruct x1 as [eb [wfb _]].
      assert (hc' : nth_error (ind_ctors idecl) k' = Some cd) by (rw ectors; exact hc).
      split; [exact (case_branch_ctx_assumption (ci := ci) (conj d hc') eb)|exact wfb]. }
    pose proof (tl := IHh6 _ _ _ _ hm hbr2 enbs hf).
    destruct (branches_to_cumul (Γ := Γ) (ci := ci) (mdecl := mdecl) (idecl := idecl) (p := p) (p2 := p2) 0 _ [br] [br2] tl
                (All2i_impl brty (fun _ _ _ x => x.1)) (All2i_impl brty2 (fun _ _ _ x => x.1)))
      as [typs cbrs].
    (* the scrutinee *)
    pose proof (enc := normal_sprop_proof h7). pose proof (enc2 := normal_sprop_proof hc2).
    subst nc nc2. cbn in ec.
    pose proof (cI := IHh7.1 _ _ _ _ hm (deep_normal_boundary _ _ _ _ _ _ _ hc2) ec).
    pose proof (cE := IHh7.2 _ _ _ _ _ _ hm hc2 ec cI).
    pose proof (hc2I := (spec_typed gaps cE).2).
    (* relevance *)
    destruct (PCUICNormalCaseRelevance.case_inductive_relevance (ci := ci) Irrelevant d w cscI erel0) as [sr1 [hr1 rr1]].
    split.
    + exact (cumul_Case typing Σ Γ Conv ci p p2 psI psI2 c c2 [br] [br2] typs _ _ mdecl idecl
               d hretI cscI cbtI hretI2 cscI2 cbtI2 cpred cE cbrs).
    + intro wu. pose proof (bl2 := whne_case_blocked (ci := ci) erel0 wu).
      exact (dne_Case_irrel Σ Γ ci p p2 psI psI2 c c2 [br] [br2] typs _ _ mdecl idecl
               d hretI cscI cbtI hretI2 cscI2 cbtI2 bl1 bl2 (sr1; (hr1, rr1)) hcI hc2I cpred cbrs).
  - (* dn_neutral_case_empty *)
    intros Δ u m B0 s'0 hm hu en. cbn [to_conv_prop] in IHh1, IHh2, IHh3, IHh4.
    destruct m as [| | | | | | | | |ind npar r ni np2 nctx2 nret2 nbs2 nc2 ts2| | | | | | | | | | |]; try nf_discr.
    cbn in en.
    move/andP: en => [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [ei enp] er] eu] epar] ectx] eret] ebrs] ec] ets].
    destruct ts2; try discriminate ets.
    apply eqb_eq in ei. apply eqb_eq in enp. apply eqb_eq in er. subst ind npar r.
    destruct (neutral_case_empty_inv e0 hu)
      as [ci2 [p2 [c2 [mdecl2 [idecl2 [ps2 [nI2 [T2
          [-> [eci [enpar [erel [eni [enbs2 [d2 [ectors2 [t2 [hsp2 [hctx2 [hret2 hc2]]]]]]]]]]]]]]]]]]]].
    destruct ci as [ind npar r], ci2 as [ind2 npar2 r2]; cbn in *. subst ind2 npar2 r2.
    set (ci := {| ci_ind := ind; ci_npar := npar; ci_relevance := r |}) in *.
    subst ni. apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
    destruct (declared_inductive_uniq d d2) as [<- <-].
    pose proof (w := typing_wf_local t).
    destruct (PCUICIotaTyping.inversion_Case t)
      as [indI [psI [mdI [idI [dI [hretI [hcI [cscI [cbtI _]]]]]]]]].
    destruct (declared_inductive_uniq d dI) as [<- <-].
    pose proof (t2' := mv_typing hm t2).
    destruct (PCUICIotaTyping.inversion_Case t2')
      as [indI2 [psI2 [mdI2 [idI2 [dI2 [hretI2 [hcI2 [cscI2 [cbtI2 _]]]]]]]]].
    destruct (declared_inductive_uniq d dI2) as [<- <-].
    pose proof cscI as [_ _ consI _ epctx _ _ indinstI _ _ eidx].
    pose proof cscI2 as [_ _ consI2 _ epctx2 _ _ _ _ _ eidx2].
    cbn in eidx, eidx2. subst indI indI2.
    (* the parameters and indices, compared down the DECLARED telescope *)
    destruct (validity_sort_full (type_Ind Σ Γ ind p.(puinst) mdecl idecl w d consI)) as [sI hI].
    pose proof (srp := IHh1 _ _ _ _ _ _ hm hI hsp2 epar).
    assert (hassT : assumption_context
                      ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)]))
      by exact (PCUICChainProdInj.assumption_context_subst_instance _ _ (hIndLF _ _ _ d)).
    assert (hlenw : #|p.(pparams) ++ p.(pindices)|
                    = #|(ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)]|).
    { pose proof (hl := ctx_inst_length indinstI).
      rw context_assumptions_rev (assumption_context_len hassT) in hl. exact hl. }
    destruct (PCUICWeakeningEnvTyp.on_declared_inductive d) as [onmindI oibI].
    rw oibI.(ind_arity_eq) !subst_instance_it_mkProd_or_LetIn
       -it_mkProd_or_LetIn_app in srp.
    rw PCUICUnivSubstitutionConv.subst_instance_app_ctx in hassT, hlenw.
    pose proof (hpars := spine_rel_walk' hassT srp hlenw).
    rw -PCUICUnivSubstitutionConv.subst_instance_app_ctx in hpars.
    (* the predicate *)
    pose proof (wfP := typing_wf_local hretI).
    pose proof (hmP := IHh2 _ _ _ hm hctx2 ectx (case_predctx_assumption (ci := ci) d epctx) wfP).
    pose proof (cret := spec_sort_retype (IHh3 _ _ _ _ hmP hret2 eret) hretI).
    pose proof (ctxeq := alpha_eq_trans _ _ _ epctx (PCUICChainProdInj.eq_context_upto_names_sym epctx2)).
    pose proof (epc := case_predicate_context_eq epctx).
    assert (cpred : cumul_predicate (fun Δ t v A => spec Δ t v A) (compare_universe Σ Conv)
                      Γ p p2 (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)])) psI).
    { unfold cumul_predicate. split; [exact hpars|split; [exact eu|split; [exact ctxeq|]]].
      rw -epc. exact cret. }
    (* the scrutinee *)
    pose proof (enc := normal_sprop_proof h4). pose proof (enc2 := normal_sprop_proof hc2).
    subst nc nc2. cbn in ec.
    pose proof (cI := IHh4.1 _ _ _ _ hm (deep_normal_boundary _ _ _ _ _ _ _ hc2) ec).
    pose proof (cE := IHh4.2 _ _ _ _ _ _ hm hc2 ec cI).
    pose proof (hc2I := (spec_typed gaps cE).2).
    (* relevance and blocking *)
    destruct (PCUICNormalCaseRelevance.case_inductive_relevance (ci := ci) Irrelevant d w cscI e0) as [sr1 [hr1 rr1]].
    pose proof (bl1 := blocked_empty Σ Γ ci p c mdecl idecl _ d e hcI e0).
    pose proof (bl2 := blocked_empty Σ Γ ci p2 c2 mdecl idecl _ d e hcI2 e0).
    split.
    + exact (cumul_Case typing Σ Γ Conv ci p p2 psI psI2 c c2 [] [] [] _ _ mdecl idecl
               d hretI cscI cbtI hretI2 cscI2 cbtI2 cpred cE All3_nil).
    + intros _.
      exact (dne_Case_irrel Σ Γ ci p p2 psI psI2 c c2 [] [] [] _ _ mdecl idecl
               d hretI cscI cbtI hretI2 cscI2 cbtI2 bl1 bl2 (sr1; (hr1, rr1)) hcI hc2I cpred All3_nil).
  - (* dn_neutral_fix *)
    intros Δ u m B0 s'0 hm hu en. cbn [to_conv_prop] in IHh2, IHh3.
    destruct m; try nf_discr.
    destruct (neutral_fix_inv hu)
      as [mfix2 [decl2 [args2 [A2 [s2 [-> [e2 [t2 [t3 [hm2 hs2]]]]]]]]]].
    cbn in en. move/andP: en => [/andP [ei ends] ens]. apply eqb_eq in ei. subst index.
    destruct (IHh2 _ _ _ _ hm hm2 ends) as [htys hbods].
    destruct (PCUICCongrRight.typing_spine_inv t) as [S1 [hc1 _]].
    destruct (PCUICCongrRight.typing_spine_inv (mv_typing hm t2)) as [S2 [hc2 _]].
    destruct (inversion_Fix_data hc1) as [wfΓ [g1 [tys1 [bods1 wf1]]]].
    destruct (inversion_Fix_data hc2) as [_ [g2 [tys2 [bods2 wf2]]]].
    destruct (nth_error_all e bods1) as [hb _]. cbn in hb.
    pose proof (cm := mfix_conv_assemble hm (typing_wf_local hb) htys hbods).
    pose proof (cF := cumul_Fix typing Σ Γ Conv mfix mfix2 idx decl e wfΓ g1 g2 tys1 bods1 tys2 bods2 wf1 wf2 cm).
    pose proof (dh := dne_Fix Σ Γ mfix mfix2 idx decl e wfΓ g1 g2 tys1 bods1 tys2 bods2 wf1 wf2 cm).
    destruct (nth_error_all e tys1) as (_ & sd & hd & _). cbn in hd.
    pose proof (sr := IHh3 _ _ _ _ _ _ hm hd hs2 ens).
    split.
    + exact (spine_rel_mkApps sr _ _ cF).
    + intro wu. exact (spine_rel_decl_ne sr _ _ dh (whne_fix_prefix h1) (whne_fix_prefix wu)).
  - (* dn_neutral_red *)
    intros Δ u m B0 s0 hm hu en. cbn [to_conv_prop] in IHh1.
    pose proof h2 as h2'. depelim h2'.
    destruct (IHh1 _ _ _ _ _ hm hu en) as [cs dne].
    split.
    + exact (spec_retype cs t0 c).
    + intro wu. exact (dne_conv Σ Γ _ _ _ _ _ (dne wu) t0 c).
  - (* dn_context_nil *)
    intros Δ Ξ2 n2 hm hr en _ _. depelim hr; try nf_discr. exact hm.
  - (* dn_context_assum *)
    intros Δ' Ξ2 n2 hm hr en ha wf. cbn [to_conv_prop] in IHh1, IHh2.
    depelim hr; try nf_discr.
    cbn in en. move/andP: en => [/andP [er eA] eΔ].
    assert (ha' : assumption_context Δ) by (inversion ha; auto).
    pose proof (wf0 := wf).
    change (wf_local Σ (vass na A :: (Γ ,,, Δ))) in wf. depelim wf.
    pose proof (hm' := IHh1 _ _ _ hm hr1 eΔ ha' wf).
    pose proof (cA := IHh2 _ _ _ _ hm' hr2 eA).
    exact (ctx_move_vass hm' wf0 (eqb_relevance er) cA (spec_typed gaps cA).2).
  - (* dn_context_def *)
    intros Δ' Ξ2 n2 hm hr en ha wf. exfalso. inversion ha.
  - (* dn_branches_nil *)
    intros Δ p2 brs2 n2 hm hr e _. depelim hr; try nf_discr. constructor.
  - (* dn_branches_cons *)
    intros Δ p2 brs2 n2 hm hr en hf. cbn [to_conv_prop] in IHh1, IHh2, IHh3, IHh4.
    depelim hr; try nf_discr.
    cbn in en. move/andP: en => [/andP [/andP [ectx ety] eb] etl].
    assert (hn0 : nth_error (cdecl :: ctors) (k - k) = Some cdecl) by (now rw Nat.sub_diag).
    destruct (hf k cdecl br (le_n k) hn0 ltac:(now rw Nat.sub_diag)) as [ha wfb].
    pose proof (hmB := IHh1 _ _ _ hm hr1 ectx ha wfb).
    pose proof (cty := IHh2 _ _ _ _ hmB hr2 ety).
    pose proof (cbody := IHh3.2 _ _ _ _ _ _ hmB hr3 eb cty).
    assert (hf' : forall k' cdecl' b, S k <= k' -> nth_error ctors (k' - S k) = Some cdecl' ->
              nth_error brs (k' - S k) = Some b ->
              assumption_context (case_branch_type ci.(ci_ind) mdecl idecl p b
                                    (case_predicate_term ci mdecl idecl p) k' cdecl').1 ×
              wf_local Σ (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p b
                                   (case_predicate_term ci mdecl idecl p) k' cdecl').1)).
    { intros k' cdecl' b hle hn hb. apply hf; [lia| |];
        replace (k' - k) with (S (k' - S k)) by lia; assumption. }
    pose proof (tl := All2i_lower (IHh4 _ _ _ _ hm hr4 etl hf')).
    constructor.
    + exists br0, s. split; [now rw Nat.sub_diag|]. exact (cty, cbody).
    + eapply All2i_impl; [exact tl|]. intros k' c' b' [hle [br2 [s2 [hn rest]]]].
      exists br2, s2. split; [|exact rest].
      replace (k' - k) with (S (k' - S k)) by lia. exact hn.
  - (* dn_mfix_nil *)
    intros Δ Ξ2 defs2 n2 hm hr e. depelim hr; [|nf_discr].
    split; [constructor|intros _ _; constructor].
  - (* dn_mfix_cons *)
    intros Δ Ξ2 defs2 n2 hm hr en. cbn [to_conv_prop] in IHh1, IHh2, IHh3.
    depelim hr; [nf_discr|].
    cbn in en.
    move/andP: en => [/andP [/andP [/andP [er ea] ety] eb] etl].
    apply eqb_eq in ea.
    pose proof (cty := IHh1 _ _ _ _ hm hr1 ety).
    destruct (IHh3 _ _ _ _ hm hr3 etl) as [htl btl].
    split.
    + constructor; [|exact htl]. exact ((s; cty), (ea, eqb_relevance er)).
    + intros hlen hm'. constructor; [|exact (btl hlen hm')].
      pose proof (w := hm'.2.1).
      pose proof (hcl := wf_local_closed_context (All_local_env_app_inv w).1).
      pose proof (cl := weakening_cumulSpec0_0 w hcl cty).
      change (lift0 #|Ξ| (tSort s)) with (tSort s) in cl.
      rw -hlen in hr2.
      exact (IHh2.2 _ _ _ _ _ _ hm' hr2 eb cl).
Qed.

(** ** Shape lemmas for normalization derivations

    These inspect supplied derivations. They do not assert that convertible
    subjects have matching normal forms. *)


Local Abbreviation rigid_rec T := (forall i v params mdecl idecl, T = mkApps (tInd i v) params ->
  declared_inductive Σ i mdecl idecl -> idecl.(ind_projs) = []).

(** A type with the normal form of a weak head normal type is convertible to
    it: the reduction phase of its derivation is a conversion, and [toConv]
    compares the weak head normal forms. *)
Lemma type_nf_conv {Γ T nT s T' nT' sT} :
  deep_type_whnf Σ Γ T nT s -> deep_type Σ Γ T' nT' sT ->
  normal_form_eqb Σ nT nT' = true -> spec Γ T' T (tSort s).
Proof using wfΣ gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs.
  intros hT hT' e.
  pose proof (w := typing_wf_local (normal_derivation_type_sorting Σ _ hT)).
  unfold deep_type in hT'. depelim hT'. depelim hT'1.
  pose proof (cTT'' := normal_derivation_to_conv _ hT _ _ _ _ (ctx_move_refl w) hT'2 e).
  pose proof (cT''T' := spec_sort_retype (spec_sym c) (spec_typed gaps cTT'').2).
  exact (spec_sym (spec_trans gaps cTT'' cT''T')).
Qed.

Lemma whnf_red_refl {Γ t v} : whnf Σ Γ t -> normal_derivation Σ (nj_red Γ t v) -> v = t.
Proof using wfΣ.
  intros w h. depelim h; [reflexivity|].
  exfalso. exact (deep_whnf_nostep_det w h1).
Qed.

Lemma deep_normal_to_whnf {Γ t n T nT s} :
  deep_normal Σ Γ t n T nT s -> whnf Σ Γ T -> whnf Σ Γ t -> Sort.is_sprop s = false ->
  deep_normal_whnf Σ Γ t n T nT s.
Proof using wfΣ.
  intros h wT wt hs. unfold deep_normal in h. depelim h; [discriminate|].
  depelim h1. depelim h2.
  pose proof (eA := whnf_red_refl wT h1_1). pose proof (et := whnf_red_refl wt h2_1).
  subst A' t'. exact h3.
Qed.

Lemma relevant_sort_not_prop {Γ T s} :
  typing Σ Γ T (tSort s) -> (is_irrelevant typing Σ Γ T -> False) ->
  Sort.is_sprop s = false.
Proof using Type.
  intros hT hirr. destruct (Sort.is_sprop s) eqn:e; [|reflexivity].
  exfalso. apply hirr. exists s. split; [exact hT|].
  destruct s; cbn in e |- *; try congruence. reflexivity.
Qed.

Lemma record_not_rigid {p mdecl idecl cdecl pdecl u args} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  rigid_rec (mkApps (tInd p.(proj_ind) u) args) -> False.
Proof using Type.
  intros d hrec. destruct d as [[hdi _] [hp _]].
  rw (hrec _ _ _ _ _ eq_refl hdi) in hp. destruct (proj_arg p); discriminate hp.
Qed.

(** A neutral in weak head normal form at a rigid type normalizes as a
    neutral, at an inferred type convertible to the expected one. *)
Lemma whnf_normal_neutral {Γ t n T nT s} :
  deep_normal_whnf Σ Γ t n T nT s -> whne Σ Γ t ->
  (forall na A B, T <> tProd na A B) -> rigid_rec T ->
  ∑ A' s', normal_derivation Σ (nj_neutral Γ t n A' s') × spec Γ A' T (tSort s).
Proof using wfΣ gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs.
  intros h wt hprod hrec. pose proof (hE := deep_normal_whnf_boundary _ _ _ _ _ _ _ h).
  unfold deep_normal_whnf in h. depelim h.
  - exfalso; exact (deep_whne_not_sort _ _ _ wt).
  - exfalso; exact (deep_whne_not_product _ _ _ _ _ wt).
  - exfalso; exact (hprod _ _ _ eq_refl).
  - exfalso. pose proof (deep_whne_not_whnf_former wt) as ef.
    rw head_mkApps in ef. discriminate ef.
  - exfalso; exact (deep_whne_tConstruct_False wt).
  - exfalso; exact (record_not_rigid d hrec).
  - exfalso; exact (deep_whne_tCoFix_False wt).
  - exists A', s'. split; [assumption|]. exact (type_nf_conv hE h3 e0).
Qed.

Lemma whnf_normal_construct_syntax {Γ i k w args n T nT s} :
  deep_normal_whnf Σ Γ (mkApps (tConstruct i k w) args) n T nT s ->
  (forall na A B, T <> tProd na A B) -> rigid_rec T ->
  ∑ mdecl idecl cdecl ns T', (n = nfConstruct i k (normal_instance w) ns)
    × declared_constructor Σ (i, k) mdecl idecl cdecl
    × typing Σ Γ (mkApps (tConstruct i k w) args) T
    × normal_derivation Σ (nj_spine Γ (type_of_constructor mdecl cdecl (i, k) w) args ns T')
    × spec Γ T' T (tSort s).
Proof using wfΣ gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs.
  intros h hprod hrec. pose proof (hE := deep_normal_whnf_boundary _ _ _ _ _ _ _ h).
  unfold deep_normal_whnf in h.
  remember (mkApps (tConstruct i k w) args) as tt eqn:et. depelim h.
  - bad_mkApps.
  - bad_mkApps.
  - exfalso; exact (hprod _ _ _ eq_refl).
  - destruct (mkApps_eq_inj et eq_refl eq_refl) as [eh _]. discriminate eh.
  - destruct (mkApps_eq_inj et eq_refl eq_refl) as [eh ->]. noconf eh.
    do 5 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. exact (type_nf_conv hE h3 e0).
  - exfalso; exact (record_not_rigid d hrec).
  - destruct (mkApps_eq_inj et eq_refl eq_refl) as [eh _]. discriminate eh.
  - exfalso. subst tt.
    match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (X := normal_derivation_neutral_whne hn) end.
    cbn in X. exact (deep_whne_tConstruct_False X).
Qed.

Lemma whnf_normal_construct_nf {Γ u i k ni ns T nT s} :
  deep_normal_whnf Σ Γ u (nfConstruct i k ni ns) T nT s -> rigid_rec T ->
  ∑ w args mdecl idecl cdecl T', (u = mkApps (tConstruct i k w) args)
    × (ni = normal_instance w)
    × declared_constructor Σ (i, k) mdecl idecl cdecl
    × typing Σ Γ u T
    × normal_derivation Σ (nj_spine Γ (type_of_constructor mdecl cdecl (i, k) w) args ns T').
Proof using Type.
  intros h hrec. unfold deep_normal_whnf in h. depelim h; try congruence.
  all: try solve [exfalso; exact (record_not_rigid d hrec)].
  all: try solve [match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf _ hn) as X end; cbn in X; discriminate X].
  all: match goal with H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
      injection H as -> -> -> -> end.
  do 6 eexists. split; [reflexivity|]. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. eassumption.
Qed.

Lemma whnf_normal_cofix_syntax {Γ mfix idx args n T nT s} :
  deep_normal_whnf Σ Γ (mkApps (tCoFix mfix idx) args) n T nT s ->
  (forall na A B, T <> tProd na A B) -> rigid_rec T ->
  ∑ decl nds ns T', (n = nfCoFix idx nds ns) × (nth_error mfix idx = Some decl)
    × typing Σ Γ (mkApps (tCoFix mfix idx) args) T
    × normal_derivation Σ (nj_mfix Γ (fix_context mfix) mfix nds)
    × normal_derivation Σ (nj_spine Γ decl.(dtype) args ns T')
    × spec Γ T' T (tSort s).
Proof using wfΣ gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs.
  intros h hprod hrec. pose proof (hE := deep_normal_whnf_boundary _ _ _ _ _ _ _ h).
  unfold deep_normal_whnf in h.
  remember (mkApps (tCoFix mfix idx) args) as tt eqn:et. depelim h.
  - bad_mkApps.
  - bad_mkApps.
  - exfalso; exact (hprod _ _ _ eq_refl).
  - destruct (mkApps_eq_inj et eq_refl eq_refl) as [eh _]. discriminate eh.
  - destruct (mkApps_eq_inj et eq_refl eq_refl) as [eh _]. discriminate eh.
  - exfalso; exact (record_not_rigid d hrec).
  - destruct (mkApps_eq_inj et eq_refl eq_refl) as [eh ->]. noconf eh.
    do 4 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|]. exact (type_nf_conv hE h4 e1).
  - exfalso. subst tt.
    match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (X := normal_derivation_neutral_whne hn) end.
    cbn in X. exact (deep_whne_tCoFix_False X).
Qed.

Lemma whnf_normal_cofix_nf {Γ u idx nds ns T nT s} :
  deep_normal_whnf Σ Γ u (nfCoFix idx nds ns) T nT s -> rigid_rec T ->
  ∑ mfix args decl T', (u = mkApps (tCoFix mfix idx) args)
    × (nth_error mfix idx = Some decl)
    × typing Σ Γ u T
    × normal_derivation Σ (nj_mfix Γ (fix_context mfix) mfix nds)
    × normal_derivation Σ (nj_spine Γ decl.(dtype) args ns T').
Proof using Type.
  intros h hrec. unfold deep_normal_whnf in h. depelim h; try congruence.
  all: try solve [exfalso; exact (record_not_rigid d hrec)].
  all: try solve [match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf _ hn) as X end; cbn in X; discriminate X].
  all: match goal with H : nfCoFix _ _ _ = nfCoFix _ _ _ |- _ =>
      injection H as -> -> -> end.
  do 4 eexists. split; [reflexivity|]. split; [eassumption|].
  split; [eassumption|]. split; eassumption.
Qed.

Lemma ctor_instance {Γ i k w args mdecl idecl cdecl T} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  typing Σ Γ (mkApps (tConstruct i k w) args) T ->
  consistent_instance_ext Σ mdecl.(ind_universes) w.
Proof using wfΣ.
  intros hd h.
  destruct (PCUICCongrRight.typing_spine_inv h) as [S1 [hc1 _]].
  destruct (PCUICCongrRight.inversion_Construct hc1 _ _ _ eq_refl) as [md1 [id1 [cd1 [hd1 [cu _]]]]].
  destruct (declared_constructor_uniq hd hd1) as [<- [<- <-]].
  exact cu.
Qed.

(** Soundness of the deep comparison of types, the shape the reduction
    phase consumes. *)
Theorem deep_type_comparison_sound : DeepTypeComparisonSound Σ.
Proof using wfΣ gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs.
  intros Γ A B nA nB s hA hB e.
  pose proof (w := typing_wf_local (deep_type_typing _ _ _ _ _ hA)).
  exact (normal_derivation_to_conv _ hA _ _ _ _ (ctx_move_refl w) hB e).
Qed.

(** ** Normalizing types as terms

    A normalization of a type as a term at a sort is a normalization of it
    as a type, with the same normal form. These are structural conversions
    between derivations, independent of comparator completeness. *)
Lemma deep_normal_whnf_sort_type {Γ t n S nS s'} :
  deep_normal_whnf Σ Γ t n (tSort S) nS s' -> deep_type_whnf Σ Γ t n S.
Proof using wfΣ.
  intro h. unfold deep_normal_whnf in h.
  remember (tSort S) as A eqn:eA. depelim h; try discriminate eA.
  all: try (exfalso; destruct params as [|x params _] using rev_ind;
            [discriminate eA|rw mkApps_app in eA; discriminate eA]).
  all: try (exfalso; destruct args as [|x args _] using rev_ind;
            [discriminate eA|rw mkApps_app in eA; discriminate eA]).
  - noconf eA. exact (dn_type_sort Σ Γ s S t0 e).
  - noconf eA. exact (dn_type_prod Σ Γ na A0 B s1 s2 S nA nB t0 e h2 h3).
  - noconf eA. exact (dn_type_ind Σ Γ i u args mdecl idecl s S ns d t0 e h2).
  - noconf eA.
    (* the expected type normalizes to its own sort *)
    pose proof (h1' := h1). depelim h1'.
    2:{ exfalso. destruct args as [|x args _] using rev_ind;
        [discriminate H|rw mkApps_app in H; discriminate H]. }
    2:{ exfalso. match goal with w : normal_derivation _ (nj_whne _ (tSort _)) |- _ =>
          exact (deep_whne_not_sort _ _ _ w) end. }
    (* so the inferred type reduces to a sort *)
    destruct nA'; cbn in e0; try discriminate e0.
    pose proof (h3' := h3). depelim h3'. depelim h3'1. depelim h3'2.
    all: try (exfalso; match goal with H : nfSort _ = _ |- _ => discriminate H end).
    2:{ exfalso. match goal with hn : normal_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
          pose proof (normal_derivation_neutral_nf _ hn) as X end. cbn in X. discriminate X. }
    injection H as <-.
    pose proof (hn := dn_neutral_red Σ Γ t A' (tSort s) s'0 n h2
                        (dn_red_type Σ Γ A' (tSort s) s'0 t2 h3'1_1 h3'1_2 c) t3).
    exact (dn_type_neutral Σ Γ t n S s s'0 t1 (normal_derivation_neutral_whne h2) hn e0).
Qed.

Lemma deep_normal_sort_type {Γ t n S nS s'} :
  deep_normal Σ Γ t n (tSort S) nS s' -> deep_type Σ Γ t n S.
Proof using wfΣ.
  intro h. unfold deep_normal in h.
  remember (tSort S) as A eqn:eA. depelim h.
  - exfalso. subst A.
    destruct (PCUICNormalDet.deep_type_sort_inv h) as [_ es].
    pose proof (normal_sort_eqb_prop_l es) as ep.
    destruct S; discriminate ep.
  - subst A. pose proof (h1' := h1). depelim h1'.
    pose proof (eA' := whred_tSort h1'1). subst A'.
    pose proof (h2' := h2). depelim h2'.
    pose proof (hw := deep_normal_whnf_sort_type h3).
    exact (dn_type_red Σ Γ t t' n S (dn_red_type Σ Γ t t' S t3 h2'1 h2'2 c0) hw).
Qed.

Context {norm : DeepNormalizationIn Σ}.

(** Stability of irrelevant-case tests still needs completeness of type
    comparison. This is not supplied by unary normalization or Property 1. *)
(** The reverse bridge records the precise strength of the remaining
    obligation. Under unary normalization, type and term comparison
    completeness imply each other; reducing the latter to the former does
    not establish either one from Property 1. *)
Theorem type_comparison_complete_of_normal (hComplete : NormalComparisonComplete Σ) :
  DeepTypeComparisonComplete Σ.
Proof using wfΣ norm.
  intros Γ A B nA nB s hA hB hc.
  pose proof (hAS := deep_type_typing _ _ _ _ _ hA).
  pose proof (hBS := deep_type_typing _ _ _ _ _ hB).
  pose proof (hs := type_Sort Σ Γ s (typing_wf_local hAS) (typing_wf_sort wfΣ hAS)).
  destruct (deep_normalization_in Γ A (tSort s) (Sort.super s) hAS hs) as [nS [n ht]].
  destruct (deep_normalization_in Γ B (tSort s) (Sort.super s) hBS hs) as [mS [m hu]].
  pose proof (he := hComplete _ _ _ _ _ _ _ _ _ _ _ ht hu hc).
  exact (normal_form_eqb_trans _ _ _ _ (deep_type_unique hA (deep_normal_sort_type ht)).1
    (normal_form_eqb_trans _ _ _ _ he (deep_type_unique (deep_normal_sort_type hu) hB).1)).
Qed.

Context (hTypeComplete : DeepTypeComparisonComplete Σ).

(** ** The weak head judgments move along a conversion of the context

    The context relation is symmetric and extends along a common suffix.
    The test of an irrelevant match is stable under the move, by soundness
    and completeness of the deep comparison; so neutrality, weak head
    normality and weak head steps move on the nose. *)
Lemma ctx_move_sym {Δ Γ} : mv Δ Γ -> wf_local Σ Γ -> mv Γ Δ.
Proof using wfΣ gaps.
  intros [hc [hw hb]] hwΓ.
  split; [|split; [exact hwΓ|intro i; symmetry; exact (hb i)]].
  clear hb. revert hw hwΓ.
  induction hc as [|d d' Δ0 Γ0 hpre IH hd]; intros hw hwΓ; [constructor|].
  assert (hw0 : wf_local Σ Δ0) by (depelim hw; assumption).
  assert (hwΓ0 : wf_local Σ Γ0) by (depelim hwΓ; assumption).
  pose proof (IHc := IH hw0 hwΓ0).
  constructor; [exact IHc|].
  destruct hd as [na na' t t' s eqna eqt|na na' b t b' t' s eqna eqb eqt].
  - pose proof (c := cumulSpec0_change_pb _ _ _ _ _ _ _
                       (context_cumulativity_cumulSpec0 IHc hwΓ0 eqt.1) Conv).
    apply (all_decls_alpha_vass (s := s)); [symmetry; exact eqna|].
    split.
    + exact (cumulSpec0_change_pb _ _ _ _ _ _ _ (spec_sym c) Cumul).
    + exact (spec_typed gaps c).1.
  - pose proof (c := cumulSpec0_change_pb _ _ _ _ _ _ _
                       (context_cumulativity_cumulSpec0 IHc hwΓ0 eqt.1) Conv).
    pose proof (cb := context_cumulativity_cumulSpec0 IHc hwΓ0 eqb.1).
    apply (all_decls_alpha_vdef (s := s)); [symmetry; exact eqna| |].
    + split.
      * exact (spec_retype (spec_sym cb) (spec_typed gaps c).2 c).
      * exact (typing_retype (spec_typed gaps cb).1 (spec_typed gaps c).2 c).
    + split.
      * exact (cumulSpec0_change_pb _ _ _ _ _ _ _ (spec_sym c) Cumul).
      * exact (spec_typed gaps c).1.
Qed.

Lemma ctx_move_app_same {Δ Γ Ξ} : mv Δ Γ -> wf_local Σ (Γ ,,, Ξ) -> mv (Δ ,,, Ξ) (Γ ,,, Ξ).
Proof using wfΣ.
  intros [hc [hw hb]] hwΞ.
  destruct (context_cumulativity_wf_local hc hw hwΞ) as [hw' hc'].
  split; [exact hc'|split; [exact hw'|exact (ctx_bodies_eq_app hb)]].
Qed.

Lemma irrel_test_move {Δ Γ ci p c brs} (hm : mv Δ Γ)
    (d : irrelevant_case_data Σ Γ ci p c brs) {nl nr} :
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  let d' := irrelevant_case_data_ctx hm.1 hm.2.1 d in
  ∑ nl' nr', deep_type Σ (ic_context d') (ic_left d') nl' d'.(ic_sort)
    × deep_type Σ (ic_context d') (ic_right d') nr' d'.(ic_sort)
    × (normal_form_eqb Σ nl' nr' = normal_form_eqb Σ nl nr).
Proof using wfΣ gaps hSorts norm hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete.
  intros hl hr d'.
  destruct (deep_type_normalization_in _ _ _ d'.(ic_left_typing)) as [nl' hl'].
  destruct (deep_type_normalization_in _ _ _ d'.(ic_right_typing)) as [nr' hr'].
  exists nl', nr'. split; [exact hl'|split; [exact hr'|]].
  pose proof (wfΓ := (All_local_env_app_inv d.(ic_context_wf)).1).
  pose proof (hmΞ := ctx_move_app_same hm d.(ic_context_wf)).
  pose proof (hmΞ' := ctx_move_app_same (ctx_move_sym hm wfΓ) d'.(ic_context_wf)).
  destruct (normal_form_eqb Σ nl' nr') eqn:e', (normal_form_eqb Σ nl nr) eqn:e;
    try reflexivity; exfalso.
  - pose proof (cΔ := normal_derivation_to_conv _ hl' _ _ _ _
                        (ctx_move_refl d'.(ic_context_wf)) hr' e').
    pose proof (cΓ := mv_spec hmΞ' cΔ).
    rw (hTypeComplete _ _ _ _ _ _ hl hr cΓ) in e. discriminate e.
  - pose proof (cΓ := normal_derivation_to_conv _ hl _ _ _ _
                        (ctx_move_refl d.(ic_context_wf)) hr e).
    pose proof (cΔ := mv_spec hmΞ cΓ).
    rw (hTypeComplete _ _ _ _ _ _ hl' hr' cΔ) in e'. discriminate e'.
Qed.

Theorem irrelevant_test_move : IrrelevantTestMoveStatement Σ.
Proof using wfΣ gaps hSorts norm hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete.
  intros Γ Δ ci p c brs hc hw hb d nl nr hl hr.
  exact (irrel_test_move (hc, (hw, hb)) d hl hr).
Qed.

Definition move_prop (j : normalization_judgment) : Type :=
  match j with
  | nj_whne Γ t => forall Δ, mv Δ Γ -> whne Σ Δ t
  | nj_whnf Γ t => forall Δ, mv Δ Γ -> whnf Σ Δ t
  | nj_step Γ t u => forall Δ, mv Δ Γ -> whred1 Σ Δ t u
  | _ => unit
  end.

Lemma normal_derivation_move j (h : normal_derivation Σ j) : move_prop j.
Proof using wfΣ gaps hSorts norm hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete.
  induction h; cbn [move_prop] in *; try exact tt.
  - intros Δ hm. apply dn_beta.
  - intros Δ hm. apply dn_zeta.
  - intros Δ hm. apply dn_rel. rw (hm.2.2 i). exact e.
  - intros Δ hm. exact (dn_delta Σ Δ c decl body u d e).
  - intros Δ hm. eapply dn_iota; [exact (mv_typing hm t)|exact (mv_typing hm t0)|exact e|exact e0|exact e1].
  - intros Δ hm. destruct (irrel_test_move hm d h1 h2) as [nl' [nr' [hl' [hr' ee]]]].
    rw e in ee. exact (dn_iota_irrel Σ Δ ci p c brs _ nl' nr' hl' hr' ee).
  - intros Δ hm. exact (dn_cofix_case Σ Δ ci p mfix idx args narg fn brs T (mv_typing hm t) e e0).
  - intros Δ hm. exact (dn_cofix_proj Σ Δ p mfix idx args narg fn e).
  - intros Δ hm. exact (dn_proj Σ Δ p args u arg e).
  - intros Δ hm. destruct i as [sT [hT rT]].
    eapply dn_fix; [exact e|exact e0|exact e1|exact e2|exact (mv_typing hm t)|].
    exists sT. split; [exact (mv_typing hm hT)|exact rT].
  - intros Δ hm. eapply dn_fix_arg; [exact e|exact e0|exact (mv_typing hm t)|exact e1|exact (IHh Δ hm)].
  - intros Δ hm. exact (dn_app Σ Δ f f' a (IHh Δ hm)).
  - intros Δ hm. exact (dn_case Σ Δ ci p c c' brs T (mv_typing hm t) e (IHh Δ hm)).
  - intros Δ hm. exact (dn_proj_c Σ Δ p c c' (IHh Δ hm)).
  - intros Δ hm. apply dn_whne_rel. rw (hm.2.2 i). exact e.
  - intros Δ hm. exact (dn_whne_const Σ Δ c u decl d e).
  - intros Δ hm. exact (dn_whne_app Σ Δ f a (IHh Δ hm) e).
  - intros Δ hm. exact (dn_whne_fix_undef Σ Δ mfix idx args e).
  - intros Δ hm. exact (dn_whne_fix_short Σ Δ mfix idx args narg fn e e0).
  - intros Δ hm. exact (dn_whne_fix_stuck Σ Δ mfix idx args narg fn a e e0 (IHh Δ hm)).
  - intros Δ hm. exact (dn_whne_fix_irrel Σ Δ mfix idx args narg fn a e e0 e1).
  - intros Δ hm. exact (dn_whne_case Σ Δ ci p c brs T (mv_typing hm t) e (IHh Δ hm)).
  - intros Δ hm. destruct (irrel_test_move hm d h1 h2) as [nl' [nr' [hl' [hr' ee]]]].
    rw e in ee. exact (dn_whne_case_irrel Σ Δ ci p c brs _ nl' nr' hl' hr' ee).
  - intros Δ hm. exact (dn_whne_case_empty Σ Δ ci p c mdecl idecl indices d e (mv_typing hm t) e0).
  - intros Δ hm. exact (dn_whne_proj Σ Δ p c (IHh Δ hm)).
  - intros Δ hm. exact (dn_whnf_ne Σ Δ t (IHh Δ hm)).
  - intros Δ hm. apply dn_whnf_sort.
  - intros Δ hm. apply dn_whnf_prod.
  - intros Δ hm. apply dn_whnf_lambda.
  - intros Δ hm. apply dn_whnf_ind.
  - intros Δ hm. apply dn_whnf_construct.
  - intros Δ hm. apply dn_whnf_cofix.
Qed.

Theorem weak_head_move : WeakHeadMoveStatement Σ.
Proof using wfΣ gaps hSorts norm hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete.
  intros Δ Γ hm. split; [|split].
  - intros t h. exact (normal_derivation_move _ h Δ hm).
  - intros t h. exact (normal_derivation_move _ h Δ hm).
  - intros t u h. exact (normal_derivation_move _ h Δ hm).
Qed.


(** Conversion inversion follows from unary normalization and the proved
    reduction from term comparison to type comparison. *)
(** Property 7. *)
Theorem neutral_inversion : NeutralInversionStatement Σ.
Proof using wfΣ gaps hSorts norm hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete.
  intros Γ t u T s hT hrig wt wu hc.
  destruct hrig as (wT & hprod & hrec & hirr).
  pose proof (hs := relevant_sort_not_prop hT hirr).
  destruct (deep_normalization_in Γ t T s (spec_typed gaps hc).1 hT) as [nT [n ht]].
  destruct (deep_normalization_in Γ u T s (spec_typed gaps hc).2 hT) as [mT [m hu]].
  pose proof (e := normal_comparison_complete_of_types hTypeComplete
    _ _ _ _ _ _ _ _ _ _ _ ht hu hc).
  destruct (whnf_normal_neutral (deep_normal_to_whnf ht wT (dn_whnf_ne _ _ _ wt) hs) wt hprod hrec)
    as [A' [s' [nt cA']]].
  destruct (whnf_normal_neutral (deep_normal_to_whnf hu wT (dn_whnf_ne _ _ _ wu) hs) wu hprod hrec)
    as [B' [s'' [nu _]]].
  pose proof (w := typing_wf_local hT).
  destruct (normal_derivation_to_conv _ nt _ _ _ _ _ (ctx_move_refl w) nu e) as [_ dne].
  exact (dne_conv Σ Γ _ _ _ _ _ (dne wu) hT cA').
Qed.

(** Property 4, no-confusion half. *)
Theorem canonical_neutral : CanonicalNeutralStatement Σ.
Proof using wfΣ gaps hSorts norm hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete.
  intros Γ t u i v params s T hT hrig wt wu hc.
  destruct hrig as (wT & hprod & hrec & hirr).
  pose proof (hs := relevant_sort_not_prop hT hirr).
  destruct (deep_normalization_in Γ t T s (spec_typed gaps hc).1 hT) as [nT [n ht]].
  destruct (deep_normalization_in Γ u T s (spec_typed gaps hc).2 hT) as [mT [m hu]].
  pose proof (e := normal_comparison_complete_of_types hTypeComplete
    _ _ _ _ _ _ _ _ _ _ _ ht hu hc).
  destruct (whnf_normal_neutral (deep_normal_to_whnf ht wT (dn_whnf_ne _ _ _ wt) hs) wt hprod hrec)
    as [A' [s' [nt _]]].
  pose proof (hu' := deep_normal_to_whnf hu wT wu hs).
  pose proof (em := neutral_nf_eqb (normal_derivation_neutral_nf _ nt) e).
  unfold deep_normal_whnf in hu'. depelim hu'; try discriminate em.
  all: try solve [exfalso; exact (hprod _ _ _ eq_refl)].
  all: try solve [exfalso; exact (record_not_rigid d hrec)].
  all: match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (X := normal_derivation_neutral_whne hn) end.
  all: exact X.
Qed.

(** Property 4, constructors. *)
Theorem constructor_inj : ConstructorInjStatement Σ.
Proof using wfΣ gaps hSorts norm hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete.
  intros Γ i v params s i' k w args u T hT hrig wu hc.
  destruct hrig as (wT & hprod & hrec & hirr).
  pose proof (hs := relevant_sort_not_prop hT hirr).
  destruct (deep_normalization_in Γ _ T s (spec_typed gaps hc).1 hT) as [nT [n ht]].
  destruct (deep_normalization_in Γ u T s (spec_typed gaps hc).2 hT) as [mT [m hu]].
  pose proof (e := normal_comparison_complete_of_types hTypeComplete
    _ _ _ _ _ _ _ _ _ _ _ ht hu hc).
  destruct (whnf_normal_construct_syntax
              (deep_normal_to_whnf ht wT (dn_whnf_construct Σ Γ i' k w args) hs) hprod hrec)
    as [mdecl [idecl [cdecl [ns [T' [-> [dc [t1 [hsp1 cT']]]]]]]]].
  destruct m as [| | | | | | |i2 k2 ni ns2| | | | | | | | | | | | |]; try nf_discr.
  cbn in e. move/andP: e => [/andP [/andP [ei ek] eu] ens].
  apply eqb_eq in ei. apply eqb_eq in ek. subst i2 k2.
  destruct (whnf_normal_construct_nf (deep_normal_to_whnf hu wT wu hs) hrec)
    as [w' [args' [md2 [id2 [cd2 [T2' [-> [-> [dc2 [t2 hsp2]]]]]]]]]].
  apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
  destruct (declared_constructor_uniq dc dc2) as [<- [<- <-]].
  pose proof (ch := ctor_head_conv dc t1 t2 eu).
  destruct (validity_sort_full (spec_typed gaps ch).1) as [sC hC].
  pose proof (w0 := typing_wf_local hT).
  pose proof (sr := normal_derivation_to_conv _ hsp1 _ _ _ _ _ _ (ctx_move_refl w0) hC hsp2 ens).
  pose proof (cs := spine_rel_rigid_conv_spine sr (ctor_type_rigid (wfΣ := wfΣ) hIndLF hCtorLF dc)).
  exists w', args', mdecl, idecl, cdecl, T', s.
  split; [reflexivity|]. split; [exact dc|].
  split; [exact (ctor_instance dc t1)|]. split; [exact (ctor_instance dc t2)|].
  split; [exact eu|]. split; [exact cs|]. exact cT'.
Qed.

(** Property 4, cofixpoints. *)
Theorem cofix_inj : CoFixInjStatement Σ.
Proof using wfΣ gaps hSorts norm hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete.
  intros Γ i v params s mfix idx args u T hT hrig wu hc.
  destruct hrig as (wT & hprod & hrec & hirr).
  pose proof (hs := relevant_sort_not_prop hT hirr).
  destruct (deep_normalization_in Γ _ T s (spec_typed gaps hc).1 hT) as [nT [n ht]].
  destruct (deep_normalization_in Γ u T s (spec_typed gaps hc).2 hT) as [mT [m hu]].
  pose proof (e := normal_comparison_complete_of_types hTypeComplete
    _ _ _ _ _ _ _ _ _ _ _ ht hu hc).
  destruct (whnf_normal_cofix_syntax
              (deep_normal_to_whnf ht wT (dn_whnf_cofix Σ Γ mfix idx args) hs) hprod hrec)
    as [decl [nds [ns [T' [-> [e1 [t1 [hm1 [hsp1 cT']]]]]]]]].
  destruct m as [| | | | | | | | | | | |idx2 nds2 ns2| | | | | | | |]; try nf_discr.
  cbn in e. move/andP: e => [/andP [ei ends] ens]. apply eqb_eq in ei. subst idx2.
  destruct (whnf_normal_cofix_nf (deep_normal_to_whnf hu wT wu hs) hrec)
    as [mfix' [args' [decl' [T2' [-> [e2 [t2 [hm2 hsp2]]]]]]]].
  pose proof (w0 := typing_wf_local hT).
  destruct (normal_derivation_to_conv _ hm1 _ _ _ _ (ctx_move_refl w0) hm2 ends) as [htys hbods].
  destruct (PCUICCongrRight.typing_spine_inv t1) as [S1 [hc1 _]].
  destruct (PCUICCongrRight.typing_spine_inv t2) as [S2 [hc2 _]].
  destruct (inversion_CoFix_data hc1) as [wfΓ [g1 [tys1 [bods1 wf1]]]].
  destruct (inversion_CoFix_data hc2) as [_ [g2 [tys2 [bods2 wf2]]]].
  destruct (nth_error_all e1 bods1) as [hb _]. cbn in hb.
  pose proof (cm := mfix_conv_assemble (ctx_move_refl w0) (typing_wf_local hb) htys hbods).
  destruct (nth_error_all e1 tys1) as (_ & sd & hd & _). cbn in hd.
  pose proof (sr := normal_derivation_to_conv _ hsp1 _ _ _ _ _ _ (ctx_move_refl w0) hd hsp2 ens).
  pose proof (hr := nth_error_all e1 (wf_cofixpoint_telescopes _ _ wf1)). cbn in hr.
  pose proof (cs := spine_rel_cofix_conv_spine sr hr).
  exists mfix', args', decl, T', s.
  exact (eq_refl, (e1, (g2, (tys2, (bods2, (wf2, (cm, (cs, cT')))))))).
Qed.


End ToConv.

(** Soundness assembled from sort coherence and endpoint typing. *)
Section CoherentSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : CumulTypingStatement Σ) (hSorts : SortCoherence Σ)
  (hInj : DeepTypeCtorInjStatement Σ)
  (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ)
  (hCtorParams : @PCUICRecordEta.ctor_param_telescope cf Σ)
  (hRecordProjs : @PCUICRecordEta.record_proj_telescope cf Σ)
  (** [cumul_cofix_case] carries the reduct's typing, so raw-step soundness
      is what asks for it now; [cumul_typing] no longer does. *)
  (hCoFixCase : CoFixCaseRhsStatement Σ).

Let hP1 := PCUICInjectivity.type_ctor_inj_of_deep hInj.
Let hAg := PCUICTypeJoin.type_agreement_of_sort_coherence gaps hSorts hP1 hIndLF.
Let hSortChain := PCUICTypeJoin.chain_sort_compare_of_sort_coherence gaps hSorts hP1.
Let hProdChain := PCUICTypeJoin.chain_tProd_inj_of_sort_coherence gaps hSorts hP1.
Let hIndChain := PCUICTypeJoin.ind_chain_collapse_of_sort_coherence gaps hSorts.
Let hIndInj := PCUICTypeJoin.ind_type_inj_of_property_one hP1.

Lemma iota_irrel_indices_case_of_sort_coherence :
  PCUICAlgoConvReduction.iota_irrel_indices_case Σ.
Proof using wfΣ gaps hSorts hInj hIndLF.
  intros Γ ci mdecl idecl cdecl p br c ind1 ind2 ps s predctx ptm cbty
    hd hside hret hc1 hc2 hirr hconv.
  pose proof (wfΓ := typing_wf_local hc1).
  destruct (hAg Γ c c _ _ _ hc2 hc1 (cumul_Refl typing Σ Γ Conv c _ hc2))
    as [S21 c21].
  split.
  - destruct hirr as [s1 [hI1 r1]].
    destruct s1; cbn in r1; try discriminate r1.
    destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) hc2) as (_ & s2 & hI2 & _).
    cbn in hI2.
    destruct (hAg Γ _ _ _ _ _ hI1 hI2 (cumul_Sym typing Σ Γ Conv _ _ _ c21))
      as [S' cs].
    pose proof (e := hSortChain Γ _ _
      (chain_cons (S'; cs) (chain_nil Σ Γ _))).
    exists s2. split; [exact hI2|].
    destruct s2; cbn in e |- *; try reflexivity; exfalso; exact e.
  - pose proof (ch := PCUICTypeJoin.case_type_join_of hIndInj gaps hIndLF
                        Γ ci p c mdecl idecl ind2 ind1 ps hd hside hret hc2 hc1 (S21; c21)).
    destruct (PCUICChainProdInj.pred_spine_typed (c := c) wfΓ hd hside hc2 hret)
      as (_ & hT2 & _).
    destruct (PCUICTypeJoin.chain_collapse gaps hIndLF hSortChain
                hProdChain hIndChain hIndInj hT2 ch)
      as [S cT].
    pose proof (wext := typing_wf_local ((cumulSpec0_typing_of_boundary Σ wfΣ gaps _ _ _ _ _ hconv).1)).
    pose proof (cTw := PCUICWeakeningTyp.weakening_cumulSpec0_0 (Γ' := cbty.1) wext
                         (wf_local_closed_context wfΓ) cT).
    cbn in cTw.
    pose proof (hL1 := (cumulSpec0_typing_of_boundary Σ wfΣ gaps _ _ _ _ _ cTw).2).
    pose proof (ca := deep_conv_align gaps hAg hL1 hconv).
    exists S.
    exact (cumul_Trans typing Σ _ Conv _ _ _ (tSort S) (wf_local_closed_context wext) cTw ca).
Qed.

Theorem head_sound_of_sort_coherence : PCUICAlgoConvSound.HeadSound Σ.
Proof using wfΣ gaps hSorts hInj hIndLF hCtorLF hCtorParams hRecordProjs hCoFixCase.
  pose proof (hPi := PCUICTypeJoin.typed_product_paths_of_sort_coherence gaps hSorts hP1).
  intros Γ t u A ht hr.
  exact (PCUICAlgoConvReduction.head_sound_gen Σ Γ t A ht wfΣ
    (PCUICAlgoConvBeta.beta_obligation_of_product_paths hPi)
    iota_irrel_indices_case_of_sort_coherence
    (deep_type_comparison_sound gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs)
    hCoFixCase
    u hr).
Qed.

Theorem sound_of_sort_coherence Γ pb t u A :
  conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof using wfΣ gaps hSorts hInj hIndLF hCtorLF hCtorParams hRecordProjs hCoFixCase.
  pose proof (hJoin := PCUICTypeJoin.typing_join gaps hIndLF
    hSortChain hProdChain hIndChain hIndInj).
  exact (PCUICAlgoConvSound.impl_spec head_sound_of_sort_coherence hCtorParams hRecordProjs
    (fun Γ t u A C ht hc => PCUICTypeJoin.conversion_retype_of_join gaps hJoin Γ Conv t u A C ht hc)
    Γ pb t u A).
Qed.
End CoherentSoundness.

(** Closed soundness with the remaining endpoint-typing premises exposed. *)
Theorem sound_closed_of_residues {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ} (hInj : DeepTypeCtorInjStatement Σ)
    (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ)
    (hSorts : SortCoherence Σ) (hIndParams : @IndParamsStatement cf Σ)
    (hCoFixCase : CoFixCaseRhsStatement Σ)
    Γ pb t u A :
  conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof.
  pose proof (gaps := cumul_typing hIndLF hCtorLF
    (PCUICSortedInjectivity.sorted_type_ctor_inj_of_deep hInj)
    hSorts hIndParams).
  pose proof (hParams := ctor_param_telescope_of_parameters hIndParams
    (ind_params_let_free_of_telescope hIndLF)).
  pose proof (hProjs := deep_record_proj_telescope hIndLF hCtorLF).
  exact (sound_of_sort_coherence gaps hSorts hInj hIndLF hCtorLF
    hParams hProjs hCoFixCase Γ pb t u A).
Qed.

(** ** Coincidence *)

Section Coincidence.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {norm : DeepNormalizationIn Σ}.
Context (hIndLF : ind_telescope_let_free Σ).
Context (hCtorLF : ctor_args_let_free Σ).
Let hSorts : SortCoherence Σ := PCUICDeepTypeJoin.sort_coherence_deep (wfΣ := wfΣ).

(** Unary normalization supplies the remaining premises of [cumul_typing].
    Property 1 remains a separate assumption. *)
Context (hInj : DeepTypeCtorInjStatement Σ).

Let gaps : CumulTypingStatement Σ :=
  cumul_typing_of_normalization hIndLF hCtorLF
    (PCUICSortedInjectivity.sorted_type_ctor_inj_of_deep hInj).

Let hCtorParams : @PCUICRecordEta.ctor_param_telescope cf Σ :=
  ctor_param_telescope_of_property_one (PCUICInjectivity.type_ctor_inj_of_deep hInj)
    gaps (ind_params_let_free_of_telescope hIndLF).
Let hRecordProjs : @PCUICRecordEta.record_proj_telescope cf Σ :=
  deep_record_proj_telescope hIndLF hCtorLF.

(** Translate the assumed Property 1 to its older presentation. The two
    presentations coincide ([PCUICInjectivity.type_ctor_inj_of_deep]); this
    does not establish Property 1 independently. *)
Theorem type_ctor_inj_closed : PCUICInjectivity.TypeCtorInjStatement Σ.
Proof using hInj.
  exact (PCUICInjectivity.type_ctor_inj_of_deep hInj).
Qed.

(** Consistency of the deep test is a consequence of uniqueness of normal
    forms ([PCUICNormalDet.irrelevant_case_test_consistent]). *)

(** Soundness of one raw step.  Its three residues are discharged:
    beta by injectivity of products along chains, irrelevant iota by
    uniqueness of types, and the deep type test by [toConv]. *)
Theorem head_sound_closed : PCUICAlgoConvSound.HeadSound Σ.
Proof using wfΣ norm gaps hInj hIndLF hCtorLF.
  exact (head_sound_of_sort_coherence gaps hSorts hInj hIndLF hCtorLF
    hCtorParams hRecordProjs (deep_cofix_case_rhs hIndLF)).
Qed.

(** Soundness needs no restriction on cofixpoint type shapes. *)
Theorem sound_closed Γ pb t u A :
  conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof using wfΣ norm gaps hInj hIndLF hCtorLF.
  exact (sound_closed_of_residues hInj hIndLF hCtorLF hSorts
    (deep_ind_params_subslet (Σ := Σ)) (deep_cofix_case_rhs hIndLF)
    Γ pb t u A).
Qed.

(** Only type-comparison completeness remains here. The term inversion
    properties are theorems above, derived through the fresh-variable probe. *)
Context (hTypeComplete : DeepTypeComparisonComplete Σ).

(** Completeness relative to the remaining type-comparison obligation.
    The term inversion properties are supplied by the proved bridges above. *)
Theorem complete_closed : CompleteStatement Σ.
Proof.
  intros Γ pb t u A.
  pose proof (hHead := head_sound_closed).
  pose proof (hMove := weak_head_move gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete).
  pose proof (hAg := PCUICDeepTypeJoin.deep_type_agree (wfΣ := wfΣ) hInj gaps hIndLF).
  pose proof (hProof := PCUICDeepTypeJoin.deep_proof_agree (wfΣ := wfΣ) hInj gaps hIndLF).
  pose proof (hNe := neutral_inversion gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete).
  pose proof (hCN := canonical_neutral gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete).
  pose proof (hCI := constructor_inj gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete).
  pose proof (hCoI := cofix_inj gaps hSorts hIndLF hCtorLF hCtorParams hRecordProjs hTypeComplete).
  exact (complete gaps hHead hMove hInj hAg hProof hNe hCN hCI hCoI hIndLF hCtorLF
    hCtorParams hRecordProjs Γ pb t u A).
Qed.

(** Coincidence uses the same assumptions as [complete_closed]. *)
Theorem coincidence Γ pb t u A :
  (cumulSpec0 typing Σ Γ pb t u A -> conv_check Σ Γ pb t u A) ×
  (conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A).
Proof. exact (complete_closed Γ pb t u A, sound_closed Γ pb t u A). Qed.

End Coincidence.
