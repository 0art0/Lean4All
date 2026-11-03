(* Distributed under the terms of the MIT license. *)
(** Candidate-independent observations for source arguments that do not
    mention the block being defined.  Recursive occurrences are handled by
    the separate monotonicity construction. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorObservations
 NestedExpansionNumbering NestedGenericCompilation NestedGenericCopyCaptures NestedGenericMaterialCaptures NestedUnaryObservations.
Module ModelNestedCandidateObservations (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedConstructorObservations.ModelNestedConstructorObservations Z C.
Import L.
Set Default Goal Selector "!".
Section Candidates.
Context {cf : checker_flags} {gc : GuardChecker}
 (univs : ContextSet.t) (retro : Retroknowledge.t) (owner : kername)
 (md : mutual_inductive_body) (rest : global_declarations) (φ : universes_decl).
Let base := mk_global_env univs rest retro.
Let Σ := (base,φ).
Context (modeled : env_model base) (fresh : fresh_global owner rest)
 copy (observation : generic_source_observation Σ owner md copy).
Lemma nested_candidate_closed_term X Y v E t :
 no_ind_occ owner t -> interp (gAr rest owner md X) v E t ≡ interp (gAr rest owner md Y) v E t.
Proof.
 intro absent. eapply interp_genv_noocc; [| |exact absent].
 - intros. reflexivity.
 - apply gV_agree.
Qed.
Lemma nested_candidate_closed_arguments X Y v E :
 All (no_ind_occ owner) copy.(nncopy_arguments) ->
 generic_constructor_arguments copy (gAr rest owner md X) v E ≡
 generic_constructor_arguments copy (gAr rest owner md Y) v E.
Proof.
 intro absent. unfold generic_constructor_arguments.
 induction absent as [|t ts present tail IH]; cbn; [reflexivity|].
 exact (fequal2 (fun x xs => x :: xs) (nested_candidate_closed_term X Y v E t present) IH).
Qed.
Theorem nested_candidate_closed_observations X Y v E :
 All (no_ind_occ owner) copy.(nncopy_arguments) ->
 compiled_constructor_index Σ owner md copy observation (gAr rest owner md X) v E ≡
 compiled_constructor_index Σ owner md copy observation (gAr rest owner md Y) v E.
Proof.
 intro absent. apply compiled_constructor_index_prefix_agreement; [exact modeled| | |].
 - exact (gV_agree_rest' univs retro owner md (arities_decl md) rest X fresh).
 - exact (gV_agree_rest' univs retro owner md (arities_decl md) rest Y fresh).
 - exact (nested_candidate_closed_arguments X Y v E absent).
Qed.
(** Projection leaves can ignore recursive parameters they do not observe. *)
Theorem nested_candidate_projection_index X Y v E
 (view : unary_observation_view (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)))
 p pu parameters sort i :
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 Sort.is_propositional sort = false ->
 Forall (fun d : context_decl => d.(decl_body) = None)
   (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_params) ->
 i < (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars) ->
 no_ind_occ owner
   (nth i (List.rev (firstn (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars)
      copy.(nncopy_arguments))) (tRel 0)) ->
 nested_generic_observation_index Σ owner md copy (gso_origin _ _ _ _ observation) view
   (gAr rest owner md X) v E ≡
 nested_generic_observation_index Σ owner md copy (gso_origin _ _ _ _ observation) view
   (gAr rest owner md Y) v E.
Proof.
 intros shape informative assumptions bound absent.
 refine (trans (nested_generic_projection_index_argument Σ owner md copy
   (gso_origin _ _ _ _ observation) view (gAr rest owner md X) v E
   p pu parameters sort i shape informative assumptions bound) _).
 refine (trans (fequal (fun x => dnth p.(proj_arg) (psnd x))
   (nested_candidate_closed_term X Y v E _ absent)) _).
 exact (sym (nested_generic_projection_index_argument Σ owner md copy
   (gso_origin _ _ _ _ observation) view (gAr rest owner md Y) v E
   p pu parameters sort i shape informative assumptions bound)).
Qed.

Corollary nested_candidate_projection_source X Y v E
 (view : unary_observation_view (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)))
 p pu parameters sort i :
 generic_material_leaf_observation Σ owner md copy (gso_origin _ _ _ _ observation) = Some view ->
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 Sort.is_propositional sort = false ->
 Forall (fun d : context_decl => d.(decl_body) = None)
   (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_params) ->
 i < (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars) ->
 no_ind_occ owner
   (nth i (List.rev (firstn (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars)
      copy.(nncopy_arguments))) (tRel 0)) ->
 ind_sem (gAr rest owner md X) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (nested_generic_observation_parameters Σ owner md copy (gso_origin _ _ _ _ observation)
     (gAr rest owner md X) v E) ≡
 ind_sem (gAr rest owner md Y) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (nested_generic_observation_parameters Σ owner md copy (gso_origin _ _ _ _ observation)
     (gAr rest owner md Y) v E).
Proof.
 intros computed shape informative assumptions bound absent.
 exact (nested_generic_leaf_source_factorization Σ owner md copy
   (gso_origin _ _ _ _ observation) view (gAr rest owner md X) v E
   (gAr rest owner md Y) v E computed
   (nested_candidate_projection_index X Y v E view p pu parameters sort i
     shape informative assumptions bound absent)).
Qed.

(** A single bounded auxiliary fibre realizes both candidate-dependent sources. *)
Theorem nested_candidate_projection_shared_auxiliary X Y v E n
 (view : unary_observation_view (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)))
 p pu parameters sort i :
 generic_material_leaf_observation Σ owner md copy (gso_origin _ _ _ _ observation) = Some view ->
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 Sort.is_propositional sort = false ->
 Forall (fun d : context_decl => d.(decl_body) = None)
   (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_params) ->
 i < (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars) ->
 no_ind_occ owner
   (nth i (List.rev (firstn (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars)
      copy.(nncopy_arguments))) (tRel 0)) ->
 nested_generic_observation_index Σ owner md copy (gso_origin _ _ _ _ observation) view
   (gAr rest owner md X) v E ∈ 𝕍 n ->
 let aux := Observed.observed_family n
   (nested_generic_observation_index Σ owner md copy (gso_origin _ _ _ _ observation) view
      (gAr rest owner md X) v E) in
 ind_sem (gAr rest owner md X) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (nested_generic_observation_parameters Σ owner md copy (gso_origin _ _ _ _ observation)
     (gAr rest owner md X) v E) ≡ aux ∧
 ind_sem (gAr rest owner md Y) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (nested_generic_observation_parameters Σ owner md copy (gso_origin _ _ _ _ observation)
     (gAr rest owner md Y) v E) ≡ aux.
Proof.
 intros computed shape informative assumptions bound absent small. cbn. split.
 - exact (nested_generic_leaf_auxiliary_realization Σ owner md copy
     (gso_origin _ _ _ _ observation) view (gAr rest owner md X) v E n computed small).
 - exact (trans (sym (nested_candidate_projection_source X Y v E view p pu parameters
     sort i computed shape informative assumptions bound absent))
     (nested_generic_leaf_auxiliary_realization Σ owner md copy
       (gso_origin _ _ _ _ observation) view (gAr rest owner md X) v E n computed small)).
Qed.

Corollary nested_candidate_closed_source X Y v E :
 Sort.is_propositional (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort) = false ->
 All (no_ind_occ owner) copy.(nncopy_arguments) ->
 ind_sem (gAr rest owner md X) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (generic_constructor_arguments copy (gAr rest owner md X) v E) ≡
 ind_sem (gAr rest owner md Y) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (generic_constructor_arguments copy (gAr rest owner md Y) v E).
Proof.
 intros informative absent. apply generic_constructor_source_factorization; [exact informative|].
 exact (nested_candidate_closed_observations X Y v E absent).
Qed.
Corollary nested_candidate_closed_auxiliary X Y v E n :
 All (no_ind_occ owner) copy.(nncopy_arguments) ->
 Constructors.observed_constructor_family (gso_constructor_count _ _ _ _ observation) n
   (compiled_constructor_index Σ owner md copy observation (gAr rest owner md X) v E) ≡
 Constructors.observed_constructor_family (gso_constructor_count _ _ _ _ observation) n
   (compiled_constructor_index Σ owner md copy observation (gAr rest owner md Y) v E).
Proof. intro absent. apply fequal. now apply nested_candidate_closed_observations. Qed.
End Candidates.
End ModelNestedCandidateObservations.
