(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICUnivSubst PCUICInduction PCUICSubstitution PCUICSubslet PCUICContextSubst PCUICClosed
  PCUICTyping PCUICWeakeningEnvTyp PCUICCumulativitySpec PCUICGlobalEnv
  PCUICNormalSound PCUICNormalReduction PCUICValidityFull PCUICValidityProj
  PCUICIndSpine PCUICNormal.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Derive Signature for normal_derivation.

Lemma deep_whred_ind {cf : checker_flags} {Σ Γ i u args t} :
  whred Σ Γ (mkApps (tInd i u) args) t -> t = mkApps (tInd i u) args.
Proof.
  unfold whred. intro h. depelim h; [reflexivity|].
  exfalso. exact (deep_whred1_tInd h1).
Qed.

Section InductiveSpine.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma deep_type_ind_spine {Γ i u args n S mdecl idecl} :
  declared_inductive Σ i mdecl idecl ->
  deep_type Σ Γ (mkApps (tInd i u) args) n S ->
  ∑ ns s, normal_derivation Σ (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s)).
Proof.
  intros hd h. unfold deep_type in h. depelim h. depelim h1.
  pose proof (deep_whred_ind h1_1) as e. subst A'.
  depelim h2.
  - pose proof (f_equal head H) as ehd. rewrite head_mkApps in ehd. discriminate ehd.
  - pose proof (f_equal head H) as ehd. rewrite head_mkApps in ehd. discriminate ehd.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea]. noconf eh. subst args0.
    pose proof (declared_inductive_to_gen (wfΣ := wfΣ) hd) as hd'.
    pose proof (declared_inductive_to_gen (wfΣ := wfΣ) d) as d'.
    destruct (declared_inductive_inj hd' d') as [em ei]. subst.
    do 2 eexists. eassumption.
  - match goal with hn : normal_derivation _ (nj_whne _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former hn) as ehead
    end.
    rewrite head_mkApps in ehead. discriminate ehead.
Qed.
End InductiveSpine.

Section TelescopeArguments.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Reading a deep spine through a known telescope recovers the canonical
    substitution for its assumptions. Let entries consume no arguments;
    both the explicit let rule and an operational zeta step are accepted. *)
Lemma deep_spine_subslet {Γ} Δ {B args ns B'} :
  #|args| = context_assumptions Δ ->
  normal_derivation Σ (nj_spine Γ (it_mkProd_or_LetIn Δ B) args ns B') ->
  subslet Σ Γ (List.rev args) (smash_context [] Δ).
Proof.
  revert B args ns B'.
  induction Δ using ctx_length_rev_ind; intros B args ns B' hlen sp.
  - cbn in hlen. destruct args; [constructor|discriminate].
  - rename Γ0 into Δ. rename X into IH.
    rewrite it_mkProd_or_LetIn_app in sp.
    rewrite context_assumptions_app in hlen.
    destruct d as [na [b|] ty]; cbn in sp, hlen |- *.
    + rewrite smash_context_app_def. rewrite Nat.add_0_r in hlen.
      depelim sp.
      * rewrite (smash_context_no_assumptions (subst_context [b] 0 Δ)); [len; lia|].
        constructor.
      * refine (IH (subst_context [b] 0 Δ) _ _ _ _ _ _ _); [len; lia|len; lia|].
        rewrite /subst1 subst_it_mkProd_or_LetIn in sp. exact sp.
      * depelim sp1.
        refine (IH (subst_context [b] 0 Δ) _ _ _ _ _ _ _); [len; lia|len; lia|].
        rewrite /subst1 subst_it_mkProd_or_LetIn in sp2. exact sp2.
    + rewrite smash_context_app_ass.
      destruct args as [|a args]; [cbn in hlen; lia|].
      cbn in hlen. depelim sp.
      * cbn [List.rev].
        apply (subslet_app Σ Γ (List.rev args) [a] (smash_context [] Δ) [vass na ty]).
        -- rewrite -(smash_context_subst []) subst_context_nil.
           refine (IH (subst_context [a] 0 Δ) _ _ _ _ _ _ _); [len; lia|len; lia|].
           rewrite /subst1 subst_it_mkProd_or_LetIn in sp3. exact sp3.
        -- apply subslet_ass_tip. exact (deep_normal_typing _ _ _ _ _ _ sp1).2.
      * exfalso. exact (deep_whred1_tProd sp1).
Qed.
End TelescopeArguments.

Section Parameters.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.

(** Deep normalization of an applied inductive exposes the spine through
    its declared arity. This recovers parameter typing directly; no
    conversion-chain injectivity or specification-presupposition theorem
    is used. The sorting is explicit for callers working inside validity. *)
Theorem deep_ind_params_subslet_at {Γ ind mdecl idecl u args s} :
  declared_inductive Σ ind mdecl idecl ->
  typing Σ Γ (mkApps (tInd ind u) args) (tSort s) ->
  #|args| = ind_npars mdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u *
    subslet Σ Γ (List.rev args) (smash_context [] mdecl.(ind_params)@[u]).
Proof.
  intros hd hs hlen. split.
  - exact (ind_app_type_args hd (typing_ind_app_type hs ind u args eq_refl)).1.
  - destruct (deep_type_normalization_in Γ _ s hs) as [n hn].
    destruct (deep_type_ind_spine hd hn) as [ns [s' sp]].
    destruct (on_declared_inductive hd) as [onmind oib].
    rewrite oib.(ind_arity_eq) subst_instance_it_mkProd_or_LetIn in sp.
    refine (deep_spine_subslet _ _ sp).
    rewrite context_assumptions_subst_instance (onNpars onmind). exact hlen.
Qed.

Theorem deep_ind_params_subslet : @IndParamsStatement cf Σ.
Proof.
  intros Γ ind mdecl idecl u c args hd hc hlen.
  destruct (validity_sort_full hc) as [s hs].
  exact (deep_ind_params_subslet_at hd hs hlen).
Qed.
End Parameters.
