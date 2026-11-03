(* Distributed under the terms of the MIT license. *)
(** Candidate-independent observations for source arguments that do not
    mention the block being defined.  Recursive occurrences are handled by
    the separate monotonicity construction. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorObservations
 NestedExpansionNumbering NestedGenericCompilation NestedGenericCopyCaptures.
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
