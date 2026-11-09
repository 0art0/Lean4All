(* Distributed under the terms of the MIT license. *)
(** Discharge the semantic premises of uniform specialization for the existing
    supported singleton containers. Staged uniformity certificates remain source
    evidence; monotonicity and universe bounds are derived, not supplied anew.
    This does not construct the simultaneous signature for a new nested block. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory SupportedSpec ModelNestedLawfulSlices ModelNestedStagedUniformity NestedFixedPoint.

Lemma variant_telescope_nonrecursive kn T :
 Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true) T ->
 rec_args_ok kn [] T.
Proof.
 induction 1 as [|[na b A s] T [absent body] tail IH]; [reflexivity|].
 cbn in *. destruct b; cbn; [exact IH|]. rw absent. exact IH.
Qed.
Lemma supported_informative_singleton kn md body : md.(ind_bodies) = [body] ->
 supported_decl kn md -> Sort.is_propositional body.(ind_sort) = false -> rel_block kn md.
Proof.
 intros single [variant|[propositions|recursive]] informative; [| |exact recursive].
 - unfold variant_decl in variant. rw single in variant. inversion variant as [|? ? fields rest]; subst.
   unfold rel_block. rw single. constructor; [|constructor]. split; [exact informative|].
   eapply Forall_impl; [exact fields|]. intros cd [arguments indices]. split.
   + eapply Forall_impl; [exact arguments|]. intros d [_ body_free]. exact body_free.
   + apply variant_telescope_nonrecursive. apply Forall_rev. exact arguments.
 - unfold prop_block in propositions. rw single in propositions. inversion propositions as [|? ? [sort fields] rest]; subst.
   rw informative in sort. discriminate.
Qed.

Module ModelNestedSupportedSlices (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedLawfulSlices.ModelNestedLawfulSlices Z C.
Import L.
Set Default Goal Selector "!".
Section Checked.
Context {cf : checker_flags} univs retro kn (md : mutual_inductive_body) rest
 (wfbase : wf (mk_global_env univs rest retro)) (fresh : fresh_global kn rest)
 (modeled : env_model (mk_global_env univs rest retro)) (legal : on_udecl univs md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (mk_global_env univs rest retro,md.(ind_universes)) kn md)
 (supported : supported_decl kn md) (plain : plain_positivity kn md).
Let Σ := (mk_global_env univs ((kn,InductiveDecl (arities_decl md))::rest) retro,md.(ind_universes)).
Let base := block_base (genv_of rest) kn md.
Let Family := block_lfp base kn md.
Lemma supported_container_monotone R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
 vfam_le (blockΨ base kn md R) (blockΨ base kn md S).
Proof.
 intros _ _ below. refine (blockΨ_mono base kn md (eq_sym (onNpars checked)) _ _ R S below).
 - intros X Y w. exact (uniform_source_checked_parameters univs retro kn md rest
     wfbase fresh modeled legal checked true X Y w).
 - exact (ro_hpos univs retro kn md rest checked plain).
Qed.
Lemma supported_container_fit w args :
 pars_fit (gAr_source true rest kn md Family) md w args -> pars_fit (gAr rest kn md Family) md w args.
Proof.
 intros [enough fitted]. split; [exact enough|].
 refine (tsat_agree _ _ _ _ _ _ _ _ _ (fun _ => eqS_refl _) fitted).
 apply (tagree_tclosed (declared_name (mk_global_env univs rest retro)) _ _ w 0).
 - exact (genv_agree_trans _ _ _ _
     (genv_agree_sym _ _ _ (gV_agree_rest' univs retro kn md md rest Family fresh))
     (gV_agree_rest' univs retro kn md (arities_decl md) rest Family fresh)).
 - exact (bo_params _ _ _ (block_ok_arities univs retro kn md rest wfbase modeled legal checked)).
Qed.
Lemma supported_container_small body (single : md.(ind_bodies) = [body]) u v j selected args :
 consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
 nth_error md.(ind_bodies) j = Some selected -> Sort.is_propositional selected.(ind_sort) = false ->
 pars_fit (gAr_source true rest kn md Family) md (subst_instance_valuation u v) args ->
 fib (bbnd md (subst_instance_valuation u v)) (Family (subst_instance_valuation u v)) j args ∈
  𝕍 (lvl (subst_instance_valuation u v) selected.(ind_sort)).
Proof.
 intros instance valid found informative fitted.
 assert (same : selected = body).
 { rw single in found. destruct j as [|j]; [cbn in found; now inversion found|].
   destruct j; cbn in found; discriminate. }
 subst selected.
 have relevant := supported_informative_singleton kn md body single supported informative.
 destruct (nested_recursive_stage_model univs retro kn md rest wfbase fresh modeled legal checked) as [stage_wf stage_model].
 exact (ro_hX univs retro kn md rest wfbase fresh modeled legal checked relevant stage_model plain
   u v j body args instance valid found informative (supported_container_fit _ _ fitted)).
Qed.
Context n body (single : md.(ind_bodies) = [body]) (bound : n <= context_assumptions md.(ind_params))
 (certificates : All (fun cd => staged_uniform_source (cumulSpec0 typing) Σ (mkInd kn 0)
   (abstract_ind_instance md) n (firstn n (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd)) body.(ind_ctors))
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}.
Theorem supported_uniform_specialization_exact prefix w args x
 (valid : slice_lawful md (global_ext_constraints Σ) w) (chosen : firstn n args ≡ prefix) :
 Family w 0 args x ↔
 nested_lfp (completed_uniform_specialization univs retro kn md rest n prefix)
   (w,(0,(skipn n args,x))).
Proof.
 exact (completed_uniform_specialization_exact univs retro kn md rest wfbase fresh modeled legal checked
   supported_container_monotone (supported_container_small body single) hInj hHeads n body single bound certificates
   prefix w args x valid chosen).
Qed.
End Checked.
End ModelNestedSupportedSlices.
