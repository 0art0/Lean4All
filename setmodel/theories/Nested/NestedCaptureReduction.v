(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.Syntax.PCUICOnFreeVars.
Require MetaRocq.PCUIC.PCUICPositivityReduction MetaRocq.PCUIC.PCUICSigmaCalculus.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SafeChecker.PCUICNestedPositivitySyntax MetaRocq.SafeChecker.PCUICNestedPositivityTransport.
Require MetaRocq.SetModel.Nested.NestedCapturePruning Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
(** Positivity's weak-head reduction preserves arbitrary capture support. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICClosed
 PCUICOnFreeVars PCUICPositivityReduction PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SupportedSpec NestedCapturePruning
 NestedCaptureMinimality NestedCaptureIndependence.
Import MetaRocq.SetModel.Nested.NestedCaptureMinimality.NestedCaptureNonrecursive.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma capture_support_iota P ind mdecl cdecl npar (p : predicate term) args br :
 forallb (on_free_vars P) p.(pparams) -> forallb (on_free_vars P) args ->
 on_free_vars (shiftnP #|br.(bcontext)| P) br.(bbody) ->
 #|args| = npar + context_assumptions cdecl.(cstr_args) ->
 #|p.(pparams)| = mdecl.(ind_npars) ->
 closedn_ctx mdecl.(ind_npars) (cstr_branch_context ind mdecl cdecl) ->
 #|br.(bcontext)| = #|cdecl.(cstr_args)| ->
 on_free_vars P (positivity_iota_red ind mdecl cdecl npar p args br).
Proof.
 intros params_supported args_supported body_supported count params context binders.
 unfold positivity_iota_red.
 set (ctx := pre_case_branch_context_gen ind mdecl cdecl p.(pparams) p.(puinst)).
 assert (context_supported : on_free_vars_ctx P ctx).
 { unfold ctx, pre_case_branch_context_gen.
   eapply on_free_vars_ctx_inst_case_context; [symmetry; exact params|exact params_supported|].
   rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars. exact context. }
 apply on_free_vars_subst.
 - rw forallb_rev. now apply forallb_skipn.
 - rw List.length_rev length_skipn count.
   replace (npar + context_assumptions cdecl.(cstr_args) - npar)
     with (context_assumptions ctx) by
     (unfold ctx, pre_case_branch_context_gen, inst_case_context;
      rw context_assumptions_subst_context context_assumptions_subst_instance
        cstr_branch_context_assumptions; lia).
   unfold expand_lets. eapply on_free_vars_expand_lets_k; [reflexivity|exact context_supported|].
   unfold ctx, pre_case_branch_context_gen, inst_case_context.
   rw subst_context_length subst_instance_length cstr_branch_context_length -binders.
   exact body_supported.
Qed.

Lemma capture_support_up_at P T s' g : on_free_vars P T -> on_free_vars P g -> on_free_vars P (up_at T s' g).
Proof.
 intros cT cg. assert (h : on_free_vars P (tUpA T s' g)) by (cbn [on_free_vars]; now rw cT cg).
 destruct T; exact h.
Qed.
Lemma capture_support_arity_core P T : on_free_vars P T -> on_free_vars P (arity_core T).
Proof.
 induction T in P |- *; cbn [arity_core]; intro cl; try exact cl.
 all: cbn in cl |- *; rtoProp; repeat split; auto.
Qed.
(** The push of an arity lift keeps the support: it reads its codomain off the
    stored arity, which is supported with the lift. *)
Lemma capture_support_upA_push P na sA sB A B T na' sA' sB' A' B' s' f a :
 arity_core T = tProd na' sA' sB' A' B' ->
 on_free_vars P (tApp na sA sB A B (tUpA T s' f) a) ->
 on_free_vars P (up_at (B' {0 := a}) s' (tApp na' sA' sB' A' B' f a)).
Proof.
 intros core cl. cbn in cl. rtoProp.
 match goal with cT : is_true (on_free_vars P T) |- _ =>
   pose proof (capture_support_arity_core _ _ cT) as cc end.
 rw core in cc. cbn in cc. rtoProp.
 apply capture_support_up_at.
 - apply on_free_vars_subst1; assumption.
 - cbn. rtoProp. repeat split; assumption.
Qed.

Section Reduction.
Context (Σ : global_env_ext).
Theorem capture_support_step Γ t u : positivity_step Σ Γ t u ->
 forall P, on_free_vars P t -> on_free_vars P u.
Proof.
 induction 1 as [na sA sB A B na' sA' sB' A' B' b a
   |na sB b B t T
   |c decl body u lookup has_body bodyclosed
   |ci k u args p brs br mdecl idecl cdecl lookup relevant ctor branch count params closed binders
   |p u pars s mfix idx args narg fn unfold
   |p u pars s args u' arg found
   |mfix idx args narg fn fixrel unfold constructor
   |mfix idx pre a suffix a' narg fn fixrel unfold count step IH
   |na sA sB A B s s' f a
   |ci p s s' c brs mdecl idecl lookup relevant
   |p u pars s0 s s' c
   |mfix idx pre a suffix s s' x narg fn fixrel unfold count lifted
   |na sA sB A B f f' a notfix step IH
   |ci p c c' brs mdecl idecl lookup relevant step IH
   |p u pars s c c' step IH
   |T s' f f' step IH
   |na sA sB A B T na' sA' sB' A' B' s s' f a core concl value
   |na sA sB A B T s' f a unpush value
   |ci p T s' c brs mdecl idecl lookup relevant value
   |p u pars s0 T s' c value
   |mfix idx pre a suffix T s' x narg fn fixrel unfold count harg value
   |T s' s1 s2 g
   |na sA sB A B T na' sA' sB' A' B' s s' f a core concl value]; intros P supported.
 - cbn in supported. rtoProp. apply on_free_vars_subst1; assumption.
 - cbn in supported. rtoProp. apply on_free_vars_subst1; assumption.
 - rw on_free_vars_subst_instance. now apply closed_on_free_vars.
 - cbn in supported. rtoProp.
   pose proof (nth_error_forallb branch H3) as supported_branch.
   move/andP: supported_branch=> [_ body_supported].
   eapply capture_support_iota; eassumption.
 - cbn in supported |- *. move/andP: supported=> [pars_supported spine]. rw pars_supported /=.
   rw on_free_vars_mkApps in spine. rw on_free_vars_mkApps. move/andP: spine=> [head arguments].
   rw arguments andb_true_r. eapply on_free_vars_unfold_cofix; eassumption.
 - cbn in supported. move/andP: supported=> [_ args_supported].
   exact (nth_error_forallb found args_supported).
 - rw on_free_vars_mkApps in supported. rw on_free_vars_mkApps. move/andP: supported=> [head arguments].
   rw arguments andb_true_r. eapply on_free_vars_unfold_fix; eassumption.
 - rw on_free_vars_mkApps in supported. rw on_free_vars_mkApps. move/andP: supported=> [head arguments].
   rw forallb_app in arguments. move/andP: arguments=> [before rest].
   cbn in rest. move/andP: rest=> [annot after].
   unfold on_free_vars_annot in annot. move/and3P: annot=> [dom cod arg].
   rw head forallb_app before /= after andb_true_r.
   unfold on_free_vars_annot. cbn. rw dom cod /=. now apply IH.
 - cbn in supported |- *. exact supported.
 - cbn in supported |- *. exact supported.
 - cbn in supported |- *. exact supported.
 - rw on_free_vars_mkApps in supported. rw on_free_vars_mkApps. move/andP: supported=> [head arguments].
   rw forallb_app in arguments. move/andP: arguments=> [before rest].
   cbn in rest. move/andP: rest=> [annot after].
   unfold on_free_vars_annot in annot. move/and3P: annot=> [dom cod arg].
   rw head forallb_app before /= after andb_true_r.
   unfold on_free_vars_annot. cbn. rw dom cod /=. rw lifted in arg. exact arg.
 - cbn in supported |- *. rtoProp. repeat split; try assumption. now apply IH.
 - cbn in supported |- *. rtoProp. repeat split; try assumption. now apply IH.
 - cbn in supported |- *. move/andP: supported=> [pars_supported scrutinee].
   rw pars_supported /=. now apply IH.
 - cbn in supported |- *. rtoProp. repeat split; try assumption. now apply IH.
 - eapply capture_support_upA_push; eassumption.
 - cbn in supported |- *. rtoProp. repeat split; assumption.
 - cbn in supported |- *. rtoProp. repeat split; assumption.
 - cbn in supported |- *. rtoProp. repeat split; assumption.
 - rw on_free_vars_mkApps in supported. rw on_free_vars_mkApps. move/andP: supported=> [head arguments].
   rw forallb_app in arguments. move/andP: arguments=> [before rest].
   cbn in rest. move/andP: rest=> [annot after].
   unfold on_free_vars_annot in annot. move/and3P: annot=> [dom cod arg].
   rw head forallb_app before /= after andb_true_r.
   unfold on_free_vars_annot. cbn. rw dom cod /=. rw harg in arg.
   cbn in arg. move/andP: arg=> [_ arg]. exact arg.
 - cbn in supported |- *. exact supported.
 - eapply capture_support_upA_push; eassumption.
Qed.
Corollary capture_support_reduction Γ t u : positivity_reduction Σ Γ t u ->
 forall P, on_free_vars P t -> on_free_vars P u.
Proof.
 induction 1 as [t|t u v step steps IH]; intros P supported; [exact supported|].
 apply IH. exact (capture_support_step Γ t u step P supported).
Qed.
End Reduction.

(** A reduction-mediated opening inherits the same valid nonrecursive mask as
    its unreduced source field. No independence check on a reduct is assumed. *)
Theorem capture_rec_args_reduced_opening_nonrecursive Σ kn Γ na s t ind u args mask :
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ -> closedn #|Γ| t ->
 rec_args_ok kn [] (List.rev Γ ++ [vass na s t]) ->
 positivity_reduction Σ Γ t (tInd ind u args) ->
 capture_prune Γ args (fun _ => false) = Some mask ->
 All (fun d => capture_block_free kn d) (capture_context mask Γ).
Proof.
 intros assumptions scoped field_scoped independent reduced computed.
 destruct (capture_rec_args_field kn Γ na s t assumptions scoped field_scoped independent)
   as [deps supported].
 pose proof (capture_support_reduction Σ Γ _ _ reduced _ supported) as arguments.
 eapply capture_prune_nonrecursive; [exact computed| |apply capture_nonrecursive_mask_only].
 unfold capture_check. apply/andP; split; [now apply/andP; split|].
 apply forallb_forall. intros i _. reflexivity.
Qed.
Theorem capture_rec_args_reduced_opening_total Σ kn Γ na s t ind u args :
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ -> closedn #|Γ| t ->
 rec_args_ok kn [] (List.rev Γ ++ [vass na s t]) ->
 positivity_reduction Σ Γ t (tInd ind u args) ->
 { mask : list bool &
   ((capture_prune Γ args (fun _ => false) = Some mask) *
    All (fun d => capture_block_free kn d) (capture_context mask Γ))%type }.
Proof.
 intros assumptions scoped field_scoped independent reduced.
 pose proof (positivity_reduction_closed Σ Γ _ _ reduced #|Γ| field_scoped) as args_scoped.
 destruct (capture_prune_total Γ args (fun _ => false) scoped args_scoped) as [mask computed].
 exists mask. split; [exact computed|].
 exact (capture_rec_args_reduced_opening_nonrecursive Σ kn Γ na s t ind u args mask
   assumptions scoped field_scoped independent reduced computed).
Defined.

(** Captures may be chosen after a certified reduction of the requested
    roots. Restoration is then a reduction statement, rather than the literal
    equality required by the raw lexical pass. No reduction is run here. *)
Theorem capture_prune_reducts_restore Σ Γ roots reducts protected mask :
 All2 (positivity_reduction Σ Γ) roots reducts ->
 capture_prune Γ reducts protected = Some mask ->
 All2 (fun original compiled =>
   (closedn (capture_count mask) compiled *
   positivity_reduction Σ Γ original (rename (capture_up mask) compiled))%type)
   roots (map (capture_term mask) reducts).
Proof.
 intros reductions computed.
 destruct (capture_prune_scope Γ reducts protected mask computed) as [_ supported].
 apply All2_map_right.
 eapply All2_impl; [exact (All2_All_mix_right supported reductions)|].
 intros original reduct [reduced [scoped restored]].
 split; [exact scoped|now rw restored].
Qed.
Theorem capture_prune_reducts_total Σ Γ roots reducts protected :
 closedn_ctx 0 Γ -> forallb (closedn #|Γ|) roots ->
 All2 (positivity_reduction Σ Γ) roots reducts ->
 { mask : list bool &
   ((capture_prune Γ reducts protected = Some mask) *
    All2 (fun original compiled =>
      (closedn (capture_count mask) compiled *
      positivity_reduction Σ Γ original (rename (capture_up mask) compiled))%type)
      roots (map (capture_term mask) reducts))%type }.
Proof.
 intros context_scoped roots_scoped reductions.
 assert (reducts_scoped : forallb (closedn #|Γ|) reducts).
 { apply All_box_forallb.
   eapply All2_All_right; [exact (All2_All_mix_left (forallb_All_box _ _ roots_scoped) reductions)|].
   intros original reduct [[scoped] reduced].
   exact (box (positivity_reduction_closed Σ Γ original reduct reduced #|Γ| scoped)). }
 destruct (capture_prune_total Γ reducts protected context_scoped reducts_scoped)
   as [mask computed].
 exists mask. split; [exact computed|].
 exact (capture_prune_reducts_restore Σ Γ roots reducts protected mask reductions computed).
Defined.

(* ---- run 212: merged from NestedCaptureZeta.v ---- *)
Module NestedCaptureZeta.
(** Capture representatives computed without a normalization oracle. Only
    leading lets whose result cache is a sort are contracted. In a typed
    input these are types/propositions, not proofs. No constant, case,
    fixpoint or proof body is unfolded. Recursion follows the original let
    body; substitution is performed after the recursive call. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.Syntax.PCUICOnFreeVars MetaRocq.PCUIC.PCUICPositivityReduction MetaRocq.PCUIC.PCUICSigmaCalculus.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SafeChecker.PCUICNestedPositivitySyntax MetaRocq.SafeChecker.PCUICNestedPositivityTransport.
Import MetaRocq.SetModel.Nested.NestedCapturePruning.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Fixpoint capture_type_zeta (t : term) : term :=
 match t with
 | tLetIn _ _ b _ body (tSort _) => subst [b] 0 (capture_type_zeta body)
 | _ => t
 end.
Lemma capture_type_zeta_nonsort na s b A body T : isSort T = false ->
 capture_type_zeta (tLetIn na s b A body T) = tLetIn na s b A body T.
Proof. destruct T; cbn; intro nonsort; try reflexivity; discriminate. Qed.
Definition capture_type_roots roots := map capture_type_zeta roots.
Definition capture_type_prune Γ roots protected :=
 capture_prune Γ (capture_type_roots roots) protected.

(** Zeta contraction commutes with every instantiation, so the reduction is
    proved on instances. The substitution theorem of the positivity steps
    needs the reduction metadata of the term (TO_REVIEW.md 104), which an
    arbitrary capture root does not have; zeta steps need none. *)
Lemma capture_type_zeta_reduction_inst Σ Γ : forall t σ,
 positivity_reduction Σ Γ t.[σ] (capture_type_zeta t).[σ].
Proof.
 fix normalize 1. intros t σ. destruct t; try apply pos_red_refl.
 destruct t4; try apply pos_red_refl.
 cbn [capture_type_zeta]. cbn [inst].
 eapply pos_red_step; [apply pos_zeta|].
 pose proof (normalize t3 (t1.[σ] ⋅ σ)) as reduced.
 have -> : (subst [t1] 0 (capture_type_zeta t3)).[σ] = (capture_type_zeta t3).[t1.[σ] ⋅ σ].
 { rw subst0_inst. now sigma. }
 have -> : t3.[up 1 σ] {0 := t1.[σ]} = t3.[t1.[σ] ⋅ σ].
 { unfold subst1. rw subst0_inst. sigma. now rw Up_comp. }
 exact reduced.
Qed.
Lemma capture_type_zeta_reduction Σ Γ t :
 positivity_reduction Σ Γ t (capture_type_zeta t).
Proof.
 have h := capture_type_zeta_reduction_inst Σ Γ t ids. now rw !subst_ids in h.
Qed.
Lemma capture_type_zeta_scoped k t : closedn k t -> closedn k (capture_type_zeta t).
Proof.
 intro scoped. exact (positivity_reduction_closed (empty_global_env, Monomorphic_ctx) [] t
   (capture_type_zeta t) (capture_type_zeta_reduction _ [] t) k scoped).
Qed.
Lemma capture_type_roots_reduction Σ Γ roots :
 All2 (positivity_reduction Σ Γ) roots (capture_type_roots roots).
Proof. induction roots; constructor; [apply capture_type_zeta_reduction|exact IHroots]. Qed.
Lemma capture_type_roots_scoped k roots :
 forallb (closedn k) roots -> forallb (closedn k) (capture_type_roots roots).
Proof.
 intro scoped. apply All_forallb, All_map. eapply All_impl; [now apply forallb_All|].
 intros t ht. now apply capture_type_zeta_scoped.
Qed.

Record capture_type_plan Γ roots protected := {
 ctp_mask : list bool;
 ctp_computed : capture_type_prune Γ roots protected = Some ctp_mask
}.
Definition capture_type_plan_total Γ roots protected :
 closedn_ctx 0 Γ -> forallb (closedn #|Γ|) roots -> capture_type_plan Γ roots protected.
Proof.
 intros context_scope root_scope.
 destruct (capture_type_prune Γ roots protected) as [mask|] eqn:computed.
 - exact {| ctp_mask := mask; ctp_computed := computed |}.
 - destruct (capture_prune_total Γ (capture_type_roots roots) protected context_scope
     (capture_type_roots_scoped #|Γ| roots root_scope)) as [mask success].
   change (capture_type_prune Γ roots protected = Some mask) in success.
   rw computed in success. discriminate.
Defined.
Theorem capture_type_plan_restore Σ Γ roots protected (plan : capture_type_plan Γ roots protected) :
 ((closedn_ctx 0 (capture_context (ctp_mask _ _ _ plan) Γ) = true) *
  All2 (fun original compiled =>
    ((closedn (capture_count (ctp_mask _ _ _ plan)) compiled = true) *
     positivity_reduction Σ Γ original (rename (capture_up (ctp_mask _ _ _ plan)) compiled))%type)
    roots (map (capture_term (ctp_mask _ _ _ plan)) (capture_type_roots roots)))%type.
Proof.
 pose proof (ctp_computed _ _ _ plan) as computed.
 split; [exact (fst (capture_prune_scope _ _ _ _ computed))|].
 eapply capture_prune_reducts_restore; [apply capture_type_roots_reduction|exact computed].
Qed.
End NestedCaptureZeta.
