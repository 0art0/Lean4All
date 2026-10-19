(* Distributed under the terms of the MIT license. *)
(** The Template walk of an inductive node's arguments along the declared
    telescope, related to [cumul_ctx_inst] in both directions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary
  PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICGlobalEnv.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionCase TemplateConversionPositive
  PCUICConversionCongruence.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_inductive_telescope_trans kn md id rawmd rawid inst
  (block : trans_minductive_body kn md = Some rawmd)
  (body : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
  template_inductive_telescope inst rawmd rawid = trans_local (List.rev (ind_telescope md id inst)).
Proof.
  unfold template_inductive_telescope, ind_telescope, trans_local.
  rw (template_translated_parameters _ _ _ block) (template_translated_indices _ _ _ _ _ _ body).
  rw map_rev. f_equal. change (map trans_decl ?x) with (trans_local x).
  rw trans_local_subst_instance. unfold app_context, trans_local. now rw map_app.
Qed.

Section TelescopeWalk.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.

Local Abbreviation walk Γ s tel args args' :=
  (template_compare_telescope (compare (trans_local Γ)) (map trans s) (trans_local tel)
    (map trans args) (map trans args')).

Lemma prefix_head_relevance {Γ Δ tel} {na : aname} {sd T}
  (h : wf_local Σ (Γ ,,, Δ ,,, List.rev (vass na sd T :: tel))) :
  Sort.is_sprop (template_relevance_sort na.(binder_relevance)) = Sort.is_sprop sd.
Proof.
  cbn in h. rw /app_context -app_assoc in h.
  change (wf_local Σ (((Γ ,,, Δ) ,, vass na sd T) ,,, List.rev tel)) in h.
  exact (template_binder_relevance_sort (All_local_env_tip (All_local_env_app_inv h).1).2).
Qed.

Lemma template_compare_telescope_step Γ s na sd T tel x xs y ys :
  walk Γ s (vass na sd T :: tel) (x :: xs) (y :: ys) =
  template_and (compare (trans_local Γ) (trans (subst s 0 T))
      (template_relevance_sort na.(binder_relevance)) (trans x) (trans y))
    (fun _ => walk Γ (x :: s) tel xs ys).
Proof. cbn. now rw trans_subst. Qed.

Lemma template_compare_telescope_let Γ s na sd body T tel xs ys :
  walk Γ s (vdef na sd body T :: tel) xs ys = walk Γ (subst0 s body :: s) tel xs ys.
Proof. cbn. now rw trans_subst. Qed.

Section Sound.
Hypothesis terms : forall Γ A s r t u,
  typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
  compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Lemma template_compare_prefix_sound Γ tel : forall Δ s s' args args',
  ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥ ->
  ∥ ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ∥ ->
  walk Γ s tel args args' = Some true ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' (subst_telescope s 0 tel) ∥.
Proof.
  induction tel as [|decl tel ih]; intros Δ s s' args args' hsub hwf hleft hright computed.
  - exact (cumul_ctx_inst_done hleft hright).
  - pose proof (hleftc := ctx_inst_cons_move hleft).
    pose proof (hrightc := ctx_inst_cons_move hright).
    destruct decl as [na [body|] T sd].
    + rw template_compare_telescope_let in computed.
      pose proof (rest := ih (Δ ,, vdef na sd body T) (subst0 s body :: s) (subst0 s' body :: s') args args'
        (prefix_extend_def (sq wfΣ) hsub (prefix_head_let hwf)) (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_def_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_def_tail hrightc)) computed).
      apply cumul_ctx_inst_cons_move.
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_def _ _ na sd (subst s 0 body) (subst s 0 T) _ _ _ r)).
    + destruct args as [|a args].
      { exfalso. destruct hleftc as [missing]. depelim missing. }
      destruct args' as [|a' args'].
      { exfalso. destruct hrightc as [missing]. depelim missing. }
      rw template_compare_telescope_step in computed.
      destruct (compare _ _ _ _ _) as [[]|] eqn:head_test; try discriminate computed.
      destruct hwf as [hw].
      pose proof (hT := prefix_head_sorted (sq hw)).
      pose proof (ha := ctx_inst_ass_head hleftc).
      pose proof (ha' := prefix_right_head (sq wfΣ) hsub hT (ctx_inst_ass_head hrightc)).
      destruct (prefix_left_sorting (sq wfΣ) hsub hT) as [sorted].
      destruct ha as [ha0], ha' as [ha'0].
      destruct (terms _ _ _ _ _ _ sorted (prefix_head_relevance hw) ha0 ha'0 head_test) as [conv].
      pose proof (rest := ih (Δ ,, vass na sd T) (a :: s) (a' :: s') args args'
        (prefix_extend hsub (sq ha0) (ctx_inst_ass_head hrightc) (sq conv)) (prefix_tail_wf (sq hw))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hrightc)) computed).
      apply cumul_ctx_inst_cons_move.
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_ass _ _ na sd (subst s 0 T) a a' _ _ _ (conv, (ha0, ha'0)) r)).
Qed.

Theorem template_compare_telescope_sound Γ tel args args'
  (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
  (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
  (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
  (computed : template_compare_telescope (compare (trans_local Γ)) [] (trans_local tel)
    (map trans args) (map trans args') = Some true) :
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥.
Proof.
  apply cumul_ctx_inst_empty_move.
  exact (template_compare_prefix_sound Γ tel [] [] [] args args' conv_subslet2_empty hwf
    (ctx_inst_empty_move hleft) (ctx_inst_empty_move hright) computed).
Qed.
End Sound.

Section Complete.
Hypothesis complete : forall Γ A s r t u answer,
  typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
  cumulSpec0 typing Σ Γ Conv t u A ->
  compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true.

Lemma template_compare_prefix_complete Γ tel : forall Δ s args args' answer,
  ∥ conv_subslet2 (Σ := Σ) Γ s s Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  cumul_ctx_inst (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ args args'
    (subst_telescope s 0 tel) ->
  walk Γ s tel args args' = Some answer -> answer = true.
Proof.
  induction tel as [|decl tel ih]; intros Δ s args args' answer hsub hwf related computed.
  - depelim related. cbn in computed. now injection computed.
  - rw subst_telescope_cons in related.
    destruct decl as [na [body|] T sd]; cbn in related.
    + rw template_compare_telescope_let in computed.
      depelim related.
      pose proof (e := subst_app_telescope [subst s 0 body] s 0 tel). cbn in e.
      rw -e in related.
      exact (ih (Δ ,, vdef na sd body T) (subst0 s body :: s) args args' answer
        (prefix_extend_def (sq wfΣ) hsub (prefix_head_let hwf)) (prefix_tail_wf hwf)
        related computed).
    + depelim related.
      pose proof (e := subst_app_telescope [i] s 0 tel). cbn in e.
      rw -e in related.
      rw template_compare_telescope_step in computed.
      destruct hwf as [hw].
      pose proof (hT := prefix_head_sorted (sq hw)).
      destruct (prefix_left_sorting (sq wfΣ) hsub hT) as [sorted].
      pose proof (typed := cumul_typing wfΣ _ Conv _ _ _ c).
      destruct (compare _ _ _ _ _) as [same|] eqn:head_test; [|discriminate computed].
      pose proof (yes := complete _ _ _ _ _ _ _ sorted (prefix_head_relevance hw) typed.1 typed.2 c head_test).
      subst same.
      exact (ih (Δ ,, vass na sd T) (i :: s) inst inst' answer
        (prefix_extend hsub (sq typed.1) (sq typed.1) (sq (cumul_Refl typing Σ Γ Conv _ _ typed.1)))
        (prefix_tail_wf (sq hw)) related computed).
Qed.

Theorem template_compare_telescope_complete Γ tel args args' answer
  (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
  (related : cumul_ctx_inst (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ args args' tel)
  (computed : template_compare_telescope (compare (trans_local Γ)) [] (trans_local tel)
    (map trans args) (map trans args') = Some answer) :
  answer = true.
Proof.
  rw -(subst_telescope_empty 0 tel) in related.
  exact (template_compare_prefix_complete Γ tel [] [] args args' answer conv_subslet2_empty hwf
    related computed).
Qed.
End Complete.
End TelescopeWalk.
