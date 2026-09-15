(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICTyping
  PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICUnivSubst PCUICUnivSubstitutionTyp PCUICWeakeningTyp PCUICValidity
  PCUICValidityCase PCUICCasePredicate PCUICIndSpine PCUICTelescopeWf
  PCUICNormal.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** The operational lookup agrees with the declared sort. These bridges
    need only a well-formed environment and the declaration's typed spine;
    they use neither normalization nor uniqueness of arbitrary typings. *)
Section Relevance.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma inductive_relevance_declared {ind mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  inductive_relevance Σ ind = Some idecl.(ind_relevance).
Proof.
  intro hd. unfold inductive_relevance.
  rewrite (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) hd)). reflexivity.
Qed.

Lemma inductive_spine_sorting {Γ ind mdecl idecl u args} :
  declared_inductive Σ ind mdecl idecl -> wf_local Σ Γ ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args
    (List.rev ((mdecl.(ind_params) ,,, idecl.(ind_indices))@[u])) ->
  typing Σ Γ (mkApps (tInd ind u) args) (tSort (idecl.(ind_sort)@[u])).
Proof.
  intros hd wfΓ cu inst.
  destruct (on_declared_inductive hd) as [_ oib].
  destruct (onArity oib) as (_ & s & har & _). cbn in har.
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) hd) as hdg.
  pose proof (typing_subst_instance_decl Σ [] _ _ _ (InductiveDecl mdecl) u
    wfΣ (proj1 hdg) har cu) as haru. cbn in haru.
  pose proof (weaken_ctx Γ wfΓ haru) as harΓ. cbn in harΓ.
  rewrite (ind_type_arity hd) in harΓ.
  pose proof (it_mkProd_or_LetIn_wf_local _ _ _ _ harΓ) as wfΔ.
  destruct (it_mkProd_or_LetIn_body _ _ _ _ harΓ) as [T hs].
  pose proof (inversion_Sort_wf hs) as ws.
  destruct (ctx_inst_spine_subst wfΔ inst) as [sub sp].
  eapply type_arity_spine.
  - exact (type_Ind Σ Γ ind u mdecl idecl wfΓ hd cu).
  - rewrite (ind_type_arity hd).
    exact (arity_spine_it_mkProd_or_LetIn_sort ws sp).
Qed.

Lemma case_inductive_relevance {Γ ci p ps mdecl idecl indices predctx} (r : relevance) :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> wf_local Σ Γ ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ ci p ps mdecl idecl indices predctx ->
  inductive_relevance Σ ci.(ci_ind) = Some r ->
  ∑ s, typing Σ Γ
    (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) (tSort s)
    * isSortRel s r.
Proof.
  intros hd wfΓ hs hr. destruct hs.
  rewrite (inductive_relevance_declared hd) in hr. inversion hr.
  exists (idecl.(ind_sort)@[p.(puinst)]). split.
  - eapply inductive_spine_sorting; eassumption.
  - apply relevance_subst.
    exact (ind_relevance_compat (on_declared_inductive hd).2).
Qed.
End Relevance.
