(* Distributed under the terms of the MIT license. *)
(** * Soundness of the comparison up to cumulativity (ruling 26, note 46)

    An accepted comparison of an inferred type [B] with an expected type [A]
    is sound in two ways.  The plan [cumul_conv] means the two types are
    related by a chain.  Any plan elaborates every term of type [B] into a
    term of type [A] whose Template image is the elaboration the checker
    computes.  The proof only uses two properties of the split backend: the
    weak head normal forms it returns, and the soundness of its conversion
    of types. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain PCUICAlphaAdmissible PCUICWfUniverses PCUICAnnotatedCumulTyping
  PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalSound
  PCUICChainCollapse PCUICArityRaise PCUICFixArgumentRelevance PCUICNormalCertificate
  PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Conversion Require PCUICErasureNormalDeterminism.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionCumul.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionElChains.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module T := Ast.
Module E := Ast.Env.
Import TemplateConversionTranslation.

Lemma template_mkApps_head {f l t} :
  T.mkApps f l = t -> (match t with T.tSort _ | T.tProd _ _ _ => True | _ => False end) ->
  (f = t) * (l = []).
Proof.
  destruct l; [now split|]. destruct f, t; cbn; intros e; try discriminate; contradiction.
Qed.

(** Only a lift or a sort translates to a sort, only a lift or a product to
    a product.  An arity lift is erased too, but it is never a type, so the
    two readers below exclude it under the lifts ([arity_unlifted]). *)
Definition arity_unlifted (t : term) : Prop :=
  match strip_up t with tUpA _ _ _ => False | _ => True end.

Lemma not_up_arity_unlifted t :
  PCUICErasureNormalDeterminism.not_up t -> arity_unlifted t.
Proof. destruct t; cbn; auto. Qed.

Lemma trans_strip_up_sort t b :
  arity_unlifted t -> trans t = T.tSort b -> strip_up t = tSort b.
Proof.
  unfold arity_unlifted.
  induction t; cbn [trans strip_up]; intros plain e; try discriminate; auto.
  all: try contradiction.
  all: try (injection e as <-; reflexivity).
  all: match type of e with T.mkApps _ _ = _ =>
    destruct (template_mkApps_head e Logic.I) as [? ?]; discriminate | _ => idtac end.
  all: match type of e with trans_prim _ ?p = _ =>
    destruct p as [? []]; cbn in e; discriminate end.
Qed.

Lemma trans_strip_up_prod t na D B :
  arity_unlifted t -> trans t = T.tProd na D B ->
  ∑ sD sB D0 B0, (strip_up t = tProd na sD sB D0 B0) × (trans D0 = D) × (trans B0 = B).
Proof.
  unfold arity_unlifted.
  induction t; cbn [trans strip_up]; intros plain e; try discriminate; auto.
  all: try contradiction.
  all: try (injection e as <- <- <-; eexists _, _, _, _; now split; [split|]).
  all: match type of e with T.mkApps _ _ = _ =>
    destruct (template_mkApps_head e Logic.I) as [? ?]; discriminate | _ => idtac end.
  all: match type of e with trans_prim _ ?p = _ =>
    destruct p as [? []]; cbn in e; discriminate end.
Qed.

Lemma template_sort_compare_sound {cf : checker_flags} (Σ : global_env_ext) b a :
  (template_universes Σ).(template_sort_compare) b a = Some true ->
  eq_sort (global_ext_constraints Σ) b a.
Proof.
  cbn. destruct eq_sort__dec as [e|]; [|discriminate]. now intros _.
Qed.

Lemma template_sort_leq_sound {cf : checker_flags} (Σ : global_env_ext) b a :
  (template_universes Σ).(template_sort_leq) b a = Some true ->
  leq_sort (global_ext_constraints Σ) b a.
Proof.
  cbn. destruct template_prepared_leq_sort_dec as [l|]; [|discriminate]. now intros _.
Qed.

(** The heads of the two types, as the comparison distinguishes them. *)
Lemma cumul_heads_cases HB HA :
  (∑ b a, (HB = T.tSort b) × (HA = T.tSort a)) +
  (∑ na D B' na' D' A', (HB = T.tProd na D B') × (HA = T.tProd na' D' A')) +
  (template_cumul_heads HB HA = cumul_heads_other).
Proof.
  destruct HB, HA; cbn; try (right; reflexivity).
  - left; left. now do 2 eexists.
  - left; right. now do 6 eexists.
Qed.

Section CumulSound.
Context {pc : PositivityCriterion} {pst : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (norm : TypingCertificates.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ)
  (hComp : DeclarativeComparisonInjectivity Σ).
Context (run : forall q, partial (template_split_response q)).

(** The weak head normal form of a type is a type convertible with it. *)
Context (head : forall Γ A s, typing Σ Γ A (tSort s) ->
  exists H, run (split_local (request_whnf (trans_local Γ) (trans A))) ↦ Some (trans H) /\
    ∥ typing Σ Γ H (tSort s) * convSpec0 typing Σ Γ  A H (tSort s) ∥).

(** An accepted conversion of two types relates them by a chain. *)
Context (conv : forall Γ B A sB sA, typing Σ Γ B (tSort sB) -> typing Σ Γ A (tSort sA) ->
  template_cumul_conv run (trans_local Γ) (trans B) (trans A) ↦ Some true ->
  ∥ Chain Σ Γ B A ∥).

Definition cumul_sound Γ B A plan : Prop :=
  (plan = cumul_conv -> ∥ Chain Σ Γ B A ∥) /\
  (forall t0, typing Σ Γ t0 B ->
    ∥ ∑ t', typing Σ Γ t' A × (trans t' = template_cumul_elaborate plan (trans t0)) ∥) /\
  ∥ PCUICArityRaise.Raise Σ Γ B A ∥.

Definition cumul_post (q : template_cumul_request) (r : template_cumul_response q) : Prop :=
  forall Γ B A sB sA plan,
    q = cumul_types (trans_local Γ) (trans B) (trans A) ->
    typing Σ Γ B (tSort sB) -> typing Σ Γ A (tSort sA) ->
    r = Some (Some plan) -> cumul_sound Γ B A plan.

Lemma value_of {X} (u : partial X) h x : u ↦ x -> value u h = x.
Proof. intros [_ e]. apply e. Qed.

(** The head of a type: a type in weak head normal form without a lift at
    its root, related to it by a chain. *)
Lemma cumul_head_view {Γ B sB h HB} :
  typing Σ Γ B (tSort sB) ->
  value (run (split_local (request_whnf (trans_local Γ) (trans B)))) h = Some HB ->
  ∥ ∑ H s, (trans H = HB) × typing Σ Γ H (tSort s) × Chain Σ Γ B H × (strip_up H = H)
    × arity_unlifted H ∥.
Proof.
  intros typed computed.
  destruct (head _ _ _ typed) as [H [ev [[hH st]]]].
  rewrite (value_of _ h _ ev) in computed. injection computed as <-.
  destruct (strip_up_chain typed) as [s1 [_ _]]. clear s1.
  destruct (strip_up_chain hH) as [s' [hS ch]].
  assert (idem : strip_up (strip_up H) = strip_up H) by (clear; induction H; cbn; auto).
  constructor. exists (strip_up H), s'.
  split; [|split; [|split; [|split]]].
  - apply trans_strip_up.
  - exact hS.
  - exact (chain_cons (sB; st) ch).
  - exact idem.
  - unfold arity_unlifted. rewrite idem.
    destruct (strip_up H) eqn:shape; try exact Logic.I.
    exact (PCUICErasureNormalDeterminism.upA_not_type wfΣ norm inj hS).
Qed.

Lemma chain_sorted_target {Γ B A} (ch : Chain Σ Γ B A) s :
  typing Σ Γ B (tSort s) -> ∑ s', typing Σ Γ A (tSort s').
Proof. exact (chain_target_sorted_any wfΣ ch s). Qed.

(** Two types related by a chain: the plan [cumul_conv]. *)
Lemma cumul_conv_leaf {Γ B A} : ∥ Chain Σ Γ B A ∥ -> cumul_sound Γ B A cumul_conv.
Proof.
  intros [ch]. split; [now constructor|split; [|constructor; exact (PCUICArityRaise.raise_chain _ _ _ _ ch)]].
  intros t0 ht. constructor. exists t0. split; [exact (chain_retype wfΣ ch ht)|reflexivity].
Qed.

Lemma chain_sort_step {Γ b a s} :
  typing Σ Γ (tSort b) (tSort s) -> wf_sort Σ a ->
  eq_sort (global_ext_constraints Σ) b a -> Chain Σ Γ (tSort b) (tSort a).
Proof.
  intros hb wa e. refine (chain_cons (Sort.super a; _) (chain_nil _ _ _)).
  apply conv_Sort; [exact (typing_wf_local hb)|exact (typing_sort_wf wfΣ hb)|exact wa|exact e].
Qed.

Lemma cumul_plan_prod_cases na D plan :
  (plan = cumul_conv) + (cumul_prod_plan na D plan = cumul_prod na D plan).
Proof. destruct plan; [now left|now right|now right]. Qed.

Lemma cumul_step_sound : funind (template_cumul_step (template_universes Σ) run)
  (fun _ => True) cumul_post.
Proof.
  intros [Γt Bt At] _. unfold template_cumul_step.
  cbn [orec_bind o_lift orec_ind_step]. intros hb.
  destruct (value _ hb) as [HB|] eqn:EB; cbn [orec_bind orec_ind_step];
    [|intros ?????? ??? [=]].
  intros ha.
  destruct (value _ ha) as [HA|] eqn:EA; cbn [orec_bind orec_ind_step];
    [|intros ?????? ??? [=]].
  destruct (cumul_heads_cases HB HA)
    as [[(b & a & -> & ->)|(na & D & B' & na' & D' & A' & -> & ->)]|other].
  - cbn [template_cumul_heads].
    destruct (template_sort_compare _ b a) as [[]|] eqn:cmp; cbn [orec_ind_step];
      [|destruct (template_sort_leq _ b a) as [[]|] eqn:leq; cbn [orec_ind_step]|];
      intros Γ B A sB sA plan e hB hA hr; try discriminate.
    all: injection e as -> -> ->; injection hr as <-.
    all: destruct (cumul_head_view hB EB) as [(HB & s & tB & hHB & chB & sHB & pB)].
    all: destruct (cumul_head_view hA EA) as [(HA & r & tA & hHA & chA & sHA & pA)].
    all: pose proof (trans_strip_up_sort _ _ pB tB) as eB; rewrite sHB in eB; subst HB.
    all: pose proof (trans_strip_up_sort _ _ pA tA) as eA; rewrite sHA in eA; subst HA.
    all: pose proof (typing_sort_wf wfΣ hHA) as wa.
    + apply cumul_conv_leaf. constructor.
      exact (chain_trans chB (chain_trans
        (chain_sort_step hHB wa (template_sort_compare_sound _ _ _ cmp)) (chain_sym chA))).
    + split; [discriminate|split].
      * intros t0 ht. constructor. exists (tUp b a t0).
        split; [|reflexivity].
        exact (chain_retype wfΣ (chain_sym chA) (type_Up _ _ _ _ _
          (chain_retype wfΣ chB ht) wa (template_sort_leq_sound _ _ _ leq))).
      * constructor. exact (PCUICArityRaise.raise_sort _ _ _ _ b a chB (chain_sym chA) wa
          (template_sort_leq_sound _ _ _ leq)).
  - cbn [template_cumul_heads].
    destruct (eqb (binder_relevance na) (binder_relevance na')) eqn:rel; cbn [orec_ind_step];
      [|intros ?????? ??? [=]].
    cbn [orec_bind o_lift orec_ind_step]. intros hd.
    destruct (value _ hd) as [[]|] eqn:ED; cbn [orec_ind_step];
      [|intros ?????? ??? [=]|intros ?????? ??? [=]].
    split; [exact Logic.I|]. intros v IH.
    destruct v as [[plan'|]|]; cbn [orec_ind_step];
      intros Γ B A sB sA plan e hB hA hr; try discriminate.
    injection e as -> -> ->; injection hr as <-.
    destruct (cumul_head_view hB EB) as [(HB & s & tB & hHB & chB & sHB & pB)].
    destruct (cumul_head_view hA EA) as [(HA & r & tA & hHA & chA & sHA & pA)].
    destruct (trans_strip_up_prod _ _ _ _ pB tB) as (sD & sX & D0 & X0 & eB & <- & <-).
    rewrite sHB in eB; subst HB.
    destruct (trans_strip_up_prod _ _ _ _ pA tA) as (sD' & sA' & D0' & A0' & eA & <- & <-).
    rewrite sHA in eA; subst HA.
    destruct (inversion_tProd hHB) as [hD0 hX0].
    destruct (inversion_tProd hHA) as [hD0' hA0'].
    destruct (conv _ _ _ _ _ (conv_boundary_vass_typ hD0) (conv_boundary_vass_typ hD0')
      (proj2 (hasdef_equiv _ _ hd) ED)) as [cd].
    pose proof (typing_wf_local hA0') as hw'.
    pose proof (normal_ctx_transport_vass_chain (na := na') (na' := na) (s' := sD) wfΣ hw' (chain_sym cd)) as tr.
    pose proof (tr.2.1 [] _ _ hX0) as hX0'. cbn in hX0'.
    destruct (IH (Γ ,, vass na' sD' D0') X0 A0' sX sA' plan' eq_refl hX0' hA0' eq_refl)
      as [ihc [ihe [ihr]]].
    destruct (cumul_plan_prod_cases na' (trans D0') plan') as [->|eplan].
    + cbn [cumul_prod_plan]. apply cumul_conv_leaf. destruct (ihc eq_refl) as [cc].
      pose proof (eqb_eq _ _ rel) as annots.
      pose proof (product_chain_lifted wfΣ norm inj hComp hHA hHB (eq_sym annots)
        (chain_sym cd) hX0' (chain_sym cc)) as pp.
      constructor. exact (chain_trans chB (chain_trans (chain_sym pp) (chain_sym chA))).
    + rewrite eplan. split; [discriminate|split].
      2:{ constructor. exact (PCUICArityRaise.raise_prod _ _ _ _ na sD sX D0 X0 na' sD' sA' D0' A0'
            chB (chain_sym cd) (chain_sym chA) ihr). }
      intros t0 ht.
      destruct (eta_body_typing wfΣ (chain_retype wfΣ chB ht) (chain_sym cd) hD0')
        as (sA0 & sB0 & A0 & B0 & happ).
      destruct (ihe _ happ) as [(t'' & ht'' & et'')].
      constructor. exists (tLambda na' sD' sA' D0' A0' t''). split.
      * exact (chain_retype wfΣ (chain_sym chA) (type_Lambda _ _ _ _ _ _ _ _ hD0' hA0' ht'')).
      * cbn [trans template_cumul_elaborate]. rewrite et''. cbn [trans].
        rewrite trans_lift. reflexivity.
  - rewrite other. cbn [orec_bind o_lift orec_ind_step]. intros hc.
    destruct (value _ hc) as [[]|] eqn:EC; cbn [orec_ind_step cumul_accept];
      intros Γ B A sB sA plan e hB hA hr; try discriminate.
    injection e as -> -> ->; injection hr as <-.
    apply cumul_conv_leaf. apply (conv _ _ _ _ _ hB hA).
    now apply (proj2 (hasdef_equiv _ _ hc)).
Qed.

Theorem template_cumul_sound {Γ B A sB sA plan} :
  typing Σ Γ B (tSort sB) -> typing Σ Γ A (tSort sA) ->
  template_cumul_with (template_universes Σ) run (trans_local Γ) (trans B) (trans A)
    ↦ Some (Some plan) ->
  cumul_sound Γ B A plan.
Proof.
  intros hB hA ev. unfold template_cumul_with in ev.
  apply (proj2 (computational_pfix_graph_iff (B := template_cumul_response) _ _ _)) in ev.
  exact (funind_graph _ _ _ _ _ cumul_step_sound Logic.I ev _ _ _ _ _ _ eq_refl hB hA eq_refl).
Qed.
Lemma cumul_policy_step_sound probe :
  funind (template_cumul_policy_step (template_universes Σ) run probe)
    (fun _ => True) cumul_post.
Proof.
 intros [Γt Bt At] _. destruct probe; [|exact (cumul_step_sound _ I)].
 cbn [template_cumul_policy_step orec_bind o_lift orec_ind_step]. intros hc.
 destruct (value _ hc) as [[]|] eqn:EC; cbn [orec_ind_step].
 - intros Γ B A sB sA plan e hB hA hr.
   injection e as -> -> ->; injection hr as <-.
   apply cumul_conv_leaf. apply (conv _ _ _ _ _ hB hA).
   now apply (proj2 (hasdef_equiv _ _ hc)).
 - exact (cumul_step_sound _ I).
 - exact (cumul_step_sound _ I).
Qed.

Theorem template_cumul_policy_sound probe {Γ B A sB sA plan} :
  typing Σ Γ B (tSort sB) -> typing Σ Γ A (tSort sA) ->
  template_cumul_policy_with (template_universes Σ) run probe
    (trans_local Γ) (trans B) (trans A) ↦ Some (Some plan) ->
  cumul_sound Γ B A plan.
Proof.
 intros hB hA ev. unfold template_cumul_policy_with in ev.
 apply (proj2 (computational_pfix_graph_iff (B := template_cumul_response) _ _ _)) in ev.
 exact (funind_graph _ _ _ _ _ (cumul_policy_step_sound probe) I ev _ _ _ _ _ _ eq_refl hB hA eq_refl).
Qed.
End CumulSound.
