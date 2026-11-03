(* Distributed under the terms of the MIT license. *)
(** A source parameter instantiated by the growing tree family is handled by
    the substituted-telescope monotonicity theorem. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Environment config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedObservationMonotonicity
  NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualCheckingTests.
Module ModelNestedSubstitutedPrefixTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := ModelNestedObservationMonotonicity.ModelNestedObservationMonotonicity Z C.
Import L.
Definition prefix_tree := tInd (mkInd nm_target 0) (abstract_ind_instance nmd_rose) [].
Definition prefix_telescope := [vass nm_name Sort.type0 (tRel 0)].
Lemma instantiated_prefix_positive :
 postel nm_target nmd_rose 0 (subst_telescope [prefix_tree] 0 prefix_telescope)
  (tInd (mkInd nm_target 0) (abstract_ind_instance nmd_rose) []).
Proof.
 cbn [prefix_tree prefix_telescope subst_telescope].
 apply pt_ass with (Γ := []); [reflexivity| |].
 - eapply mpos_concl with (idecl := nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view);
     [reflexivity|constructor|split; reflexivity].
 - eapply pt_nil with (Σ := (empty_global_env, Monomorphic_ctx)) (Γ := []). intros ind u args same.
   inversion same; constructor.
Qed.
Theorem recursive_parameter_grows g bound R R' v E bs :
 fam_le R R' ->
 tsat (gfam g nm_target bound R) v prefix_telescope
   (subst_env (gfam g nm_target bound R) v [prefix_tree] 0 E) bs ->
 tsat (gfam g nm_target bound R') v prefix_telescope
   (subst_env (gfam g nm_target bound R') v [prefix_tree] 0 E) bs.
Proof.
 intros growth typed.
 exact (fstS (positive_instantiated_telescope_mono g nm_target bound nmd_rose 0
  (mkInd nm_target 0) (abstract_ind_instance nmd_rose)
  [prefix_tree] prefix_telescope [] R R' v E bs instantiated_prefix_positive growth typed)).
Qed.
(** The instantiated source box itself grows when its tree parameter grows;
    no equality between the two parameter interpretations is assumed. *)
Theorem recursive_parameter_source_grows g bound R R' v iv :
 fam_le R R' ->
 ind_sem (gfam g nm_target bound R) nmd_parameter_block
   (nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view) [] v
   (map (interp (gfam g nm_target bound R) (subst_instance_valuation [] v) junk) [prefix_tree] ++ iv) ⊂
 ind_sem (gfam g nm_target bound R') nmd_parameter_block
   (nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view) [] v
   (map (interp (gfam g nm_target bound R') (subst_instance_valuation [] v) junk) [prefix_tree] ++ iv).
Proof.
 intro growth.
 eapply (positive_instantiated_source_mono g nm_target bound nmd_rose 0
   (mkInd nm_target 0) (abstract_ind_instance nmd_rose)
   nmd_parameter_block (nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view)
   [] [prefix_tree] [prefix_tree] R R' v iv).
 - change (context_subst [nested_binder_decl nmd_parameter] ([] ++ [prefix_tree]) [prefix_tree]).
   unfold nested_binder_decl. apply context_subst_ass. constructor.
 - reflexivity.
 - intros [|k] cd found; [|destruct k; discriminate].
   cbn in found. inversion found; subst cd.
   exact instantiated_prefix_positive.
 - exact growth.
Qed.
(** The actual parameter may also mention an enclosing local variable. *)
Definition prefix_local := tProd nm_name Sort.type0 Sort.type0 (tRel 0) prefix_tree.
Lemma instantiated_local_prefix_positive :
 postel nm_target nmd_rose 0 (subst_telescope [prefix_local] 0 prefix_telescope)
  (tInd (mkInd nm_target 0) (abstract_ind_instance nmd_rose) []).
Proof.
 cbn [prefix_local prefix_tree prefix_telescope subst_telescope].
 apply pt_ass with (Γ := []); [reflexivity| |].
 - apply mpos_ass; [reflexivity|].
   eapply mpos_concl with (idecl := nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view);
     [reflexivity|constructor|split; reflexivity].
 - eapply pt_nil with (Σ := (empty_global_env, Monomorphic_ctx)) (Γ := []).
   intros ind u args same. inversion same; constructor.
Qed.
Theorem local_recursive_parameter_source_grows g bound R R' v E iv :
 fam_le R R' ->
 ind_sem (gfam g nm_target bound R) nmd_parameter_block
   (nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view) [] v
   (map (interp (gfam g nm_target bound R) (subst_instance_valuation [] v) E) [prefix_local] ++ iv) ⊂
 ind_sem (gfam g nm_target bound R') nmd_parameter_block
   (nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view) [] v
   (map (interp (gfam g nm_target bound R') (subst_instance_valuation [] v) E) [prefix_local] ++ iv).
Proof.
 intro growth.
 eapply (positive_instantiated_source_in_context g nm_target bound nmd_rose 0
   (mkInd nm_target 0) (abstract_ind_instance nmd_rose)
   nmd_parameter_block (nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view)
   [] [prefix_local] [prefix_local] R R' v E iv).
 - change (context_subst [nested_binder_decl nmd_parameter] ([] ++ [prefix_local]) [prefix_local]).
   unfold nested_binder_decl. apply context_subst_ass. constructor.
 - reflexivity.
 - reflexivity.
 - intros [|k] cd found; [|destruct k; discriminate].
   cbn in found. inversion found; subst cd. repeat split; try reflexivity; try constructor.
   exact instantiated_local_prefix_positive.
 - exact growth.
Qed.
Section CheckedSource.
Context {cf : checker_flags} univs retro rest
 (wfbase : wf (mk_global_env univs rest retro))
 (fresh : fresh_global nm_target rest)
 (modeled : env_model (mk_global_env univs rest retro))
 (legal : on_udecl univs nmd_parameter_block.(ind_universes)).
Theorem checked_local_recursive_parameter_source_grows g bound R R' v E iv :
 fam_le R R' ->
 ind_sem (gfam g nm_target bound R) nmd_parameter_block
   (nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view) [] v
   (map (interp (gfam g nm_target bound R) (subst_instance_valuation [] v) E) [prefix_local] ++ iv) ⊂
 ind_sem (gfam g nm_target bound R') nmd_parameter_block
   (nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view) [] v
   (map (interp (gfam g nm_target bound R') (subst_instance_valuation [] v) E) [prefix_local] ++ iv).
Proof.
 intro growth.
 eapply (checked_positive_instantiated_source_in_context univs retro nm_target nmd_parameter_block rest
   wfbase fresh modeled legal (nmc_parameter_checked (mk_global_env univs rest retro,Monomorphic_ctx))
   0 (nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view) eq_refl
   g nm_target bound nmd_rose 0 (mkInd nm_target 0) (abstract_ind_instance nmd_rose)
   [] [prefix_local] [prefix_local] R R' v E iv).
 - change (context_subst [nested_binder_decl nmd_parameter] ([] ++ [prefix_local]) [prefix_local]).
   unfold nested_binder_decl. apply context_subst_ass. constructor.
 - reflexivity.
 - intros [|k] cd found; [|destruct k; discriminate].
   cbn in found. inversion found; subst cd. exact instantiated_local_prefix_positive.
 - exact growth.
Qed.
End CheckedSource.
End ModelNestedSubstitutedPrefixTests.
