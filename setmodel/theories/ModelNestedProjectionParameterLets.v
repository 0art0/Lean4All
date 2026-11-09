(* Distributed under the terms of the MIT license. *)
(** Interpret projection observations through parameter substitutions, including
    definitions in the original source parameter telescope. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubst PCUICContextSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedObservationMonotonicity
 NestedExpansionNumbering NestedGenericCopyCaptures NestedGenericMaterialCaptures NestedUnaryObservations.
Module ModelNestedProjectionParameterLets (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedObservationMonotonicity.ModelNestedObservationMonotonicity Z C.
Import L.
Set Default Goal Selector "!".
Lemma projected_parameter_substitution g v E u container args prefix i :
 genv_ok g -> context_subst (subst_instance u container.(ind_params)) args prefix ->
 tclosed (fun _ => true) 0 (ptel container) -> i < #|container.(ind_params)| ->
 penv g (subst_instance_valuation u v) container (map (interp g v E) args) i ≡
 interp g v E (nth i prefix (tRel 0)).
Proof.
 intros good substituted scoped bound.
 set (values := map (interp g v E) args).
 set (w := subst_instance_valuation u v).
 assert (ambient : tenv g v (List.rev (subst_instance u container.(ind_params))) E values i ≡
   penv g w container values i).
 { refine (trans (sndS (tsat_subst_instance g v u
       container.(ind_params) E values good) i) _).
   unfold penv, ptel, w.
   apply (sndS (tclosed_sem g (subst_instance_valuation u v)
     (fun _ => true) 0 (List.rev container.(ind_params)) E junk values
     scoped (fun j bad => match Nat.nlt_0_r j bad with end))).
   now rw List.length_rev Nat.add_0_r. }
 refine (trans (sym ambient) _).
 refine (trans (sym (substituted_prefix_context_environment g v _ _ _ E substituted i)) _).
 unfold subst_env. rw (proj2 (Nat.ltb_ge _ _) (Nat.le_0_l i)) Nat.sub_0_r.
 have length_prefix : #|prefix| = #|container.(ind_params)|.
 { symmetry. exact (eq_trans (eq_sym (subst_instance_length u container.(ind_params)))
     (context_subst_length substituted)). }
 have inside : i < #|prefix| by lia.
 rw (proj2 (Nat.ltb_lt _ _) inside).
 apply interp_ext. intro j. reflexivity.
Qed.
Section ProjectionParameters.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body)
 copy (origin : generic_copy_origin Σ owner md copy)
 (view : unary_observation_view (gco_body _ _ _ _ origin)).
Let block := gco_block _ _ _ _ origin.
Let actual := firstn block.(ind_npars) copy.(nncopy_arguments).
Theorem nested_generic_projection_index_substitution g v E p pu params sort i prefix :
 uov_type _ view = tProj p pu params sort (tRel i) ->
 Sort.is_propositional sort = false -> genv_ok g ->
 context_subst (subst_instance copy.(nncopy_instance) block.(ind_params)) actual prefix ->
 tclosed (fun _ => true) 0 (ptel block) -> i < #|block.(ind_params)| ->
 nested_generic_observation_index Σ owner md copy origin view g v E ≡
 dnth p.(proj_arg) (psnd (interp g v E (nth i prefix (tRel 0)))).
Proof.
 intros shape informative good substituted scoped bound.
 refine (trans (nested_generic_projection_index Σ owner md copy origin view g v E
   p pu params sort i shape informative) _).
 apply fequal. apply fequal.
 exact (projected_parameter_substitution g v E copy.(nncopy_instance)
   block actual prefix i good substituted scoped bound).
Qed.
(** Definitions in the parameter telescope are represented by the computed
    substitution; only the selected substituted term must omit the owner. *)
Theorem nested_generic_projection_substitution_candidates rest X Y v E p pu params sort i prefix :
 uov_type _ view = tProj p pu params sort (tRel i) ->
 Sort.is_propositional sort = false ->
 genv_ok (gAr rest owner md X) -> genv_ok (gAr rest owner md Y) ->
 context_subst (subst_instance copy.(nncopy_instance) block.(ind_params)) actual prefix ->
 tclosed (fun _ => true) 0 (ptel block) -> i < #|block.(ind_params)| ->
 no_ind_occ owner (nth i prefix (tRel 0)) ->
 nested_generic_observation_index Σ owner md copy origin view (gAr rest owner md X) v E ≡
 nested_generic_observation_index Σ owner md copy origin view (gAr rest owner md Y) v E.
Proof.
 intros shape informative goodX goodY substituted scoped bound absent.
 refine (trans (nested_generic_projection_index_substitution (gAr rest owner md X) v E
   p pu params sort i prefix shape informative goodX substituted scoped bound) _).
 refine (trans _ (sym (nested_generic_projection_index_substitution (gAr rest owner md Y) v E
   p pu params sort i prefix shape informative goodY substituted scoped bound))).
 apply fequal. apply fequal. eapply interp_genv_noocc; [| |exact absent].
 - intros. reflexivity.
 - apply gV_agree.
Qed.
Theorem nested_generic_projection_substitution_source rest X Y v E p pu params sort i prefix :
 generic_material_leaf_observation Σ owner md copy origin = Some view ->
 uov_type _ view = tProj p pu params sort (tRel i) ->
 Sort.is_propositional sort = false ->
 genv_ok (gAr rest owner md X) -> genv_ok (gAr rest owner md Y) ->
 context_subst (subst_instance copy.(nncopy_instance) block.(ind_params)) actual prefix ->
 tclosed (fun _ => true) 0 (ptel block) -> i < #|block.(ind_params)| ->
 no_ind_occ owner (nth i prefix (tRel 0)) ->
 ind_sem (gAr rest owner md X) block (gco_body _ _ _ _ origin) copy.(nncopy_instance) v
   (nested_generic_observation_parameters Σ owner md copy origin (gAr rest owner md X) v E) ≡
 ind_sem (gAr rest owner md Y) block (gco_body _ _ _ _ origin) copy.(nncopy_instance) v
   (nested_generic_observation_parameters Σ owner md copy origin (gAr rest owner md Y) v E).
Proof.
 intros computed shape informative goodX goodY substituted scoped bound absent.
 exact (nested_generic_leaf_source_factorization Σ owner md copy origin view
   (gAr rest owner md X) v E (gAr rest owner md Y) v E computed
   (nested_generic_projection_substitution_candidates rest X Y v E p pu params sort i prefix
      shape informative goodX goodY substituted scoped bound absent)).
Qed.
End ProjectionParameters.
End ModelNestedProjectionParameterLets.
