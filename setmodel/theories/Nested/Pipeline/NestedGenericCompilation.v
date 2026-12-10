(* Distributed under the terms of the MIT license. *)
(** Total constructor-candidate emission from scoped generic-positive blocks.
    Preserve expansion and capture provenance, and actual computation equations.
    This record deliberately does not assert generated positivity or typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedExpansionNumbering
 NestedGenericPositivity NestedGenericExpansion NestedGenericLexicalCaptures NestedGenericMaterialLexicalCaptures NestedGenericCopyCaptures
 NestedNumberedCompilation NestedUnaryObservations NestedGenericMaterialCaptures NestedGenericHeadCaptures NestedCompiledConclusion NestedConstructorRecords NestedOriginalConstructorRecords NestedFamilyArity.
Import MetaRocq.SetModel.Nested.Pipeline.NestedGenericHeadCaptures.NestedLexicalHeadBindings.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Section Compilation.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Record generic_compilation_candidate := {
 gcc_expanded : list nested_expanded_constructor;
 gcc_numbered : list nested_numbered_constructor;
 gcc_sources : All2 (fun source c => generic_container_expansion Σ owner md [] []
   (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
   (nested_block_constructor_sources md) gcc_expanded;
 gcc_numbering : nested_constructors_numbering [] 0 gcc_expanded gcc_numbered;
 gcc_plans : All (generic_lexical_copy_plan Σ owner target md u protected)
   (nested_numbered_constructors_copies gcc_numbered);
 gcc_material_plans : All (fun entry =>
   ∑ origin : generic_copy_origin Σ owner md entry.2, ∑ external,
     generic_material_capture_plan Σ owner md entry.2 origin external (protected entry.1))
   (nested_numbered_constructors_copies gcc_numbered);
 gcc_originals : list (nat * term);
 gcc_recorded_originals : list nested_recorded_constructor;
 gcc_copies : list nested_compiled_copy;
 gcc_recorded_copies : list nested_recorded_copy;
 gcc_originals_computed :
   nested_compile_roots owner (abstract_ind_instance md) target u #|md.(ind_bodies)|
     (nested_calls_of_plans Σ owner target md u protected _ gcc_plans)
     (nested_original_head_bindings owner (abstract_ind_instance md) target u #|md.(ind_bodies)|)
     (nested_block_constructor_sources md) gcc_numbered = Some gcc_originals;
 gcc_original_records_computed : nested_record_originals md (nested_block_constructor_sources md) gcc_originals = Some gcc_recorded_originals;
 gcc_copies_computed : nested_emit_planned_copies Σ owner target md u protected _ gcc_plans = Some gcc_copies;
 gcc_records_computed : nested_emit_recorded_forest Σ owner target md u protected gcc_numbered gcc_plans = Some gcc_recorded_copies
}.
(** Every emitted copy also has an automatically computed material plan.
    This semantic view retains the original emitter and its computation laws. *)
Definition generic_compilation_material_captures (candidate : generic_compilation_candidate) :
 All (fun entry => ∑ origin : generic_copy_origin Σ owner md entry.2, ∑ external,
   generic_material_capture_plan Σ owner md entry.2 origin external (protected entry.1))
   (nested_numbered_constructors_copies candidate.(gcc_numbered)).
Proof.
 exact candidate.(gcc_material_plans).
Defined.
(** A model-observation pass over every compiler origin. [None] records a
    pending observation class and never rejects the source declaration. *)
Record generic_source_observation (copy : nested_numbered_copy) := {
 gso_origin : generic_copy_origin Σ owner md copy;
 gso_view : option (unary_observation_view (gco_body _ _ _ _ gso_origin));
 gso_computed : gso_view = generic_material_leaf_observation Σ owner md copy gso_origin;
 gso_constructor_count : nat;
 gso_count_source : gso_constructor_count = #|(gco_body _ _ _ _ gso_origin).(ind_ctors)|;
 gso_count_copy : gso_constructor_count = #|copy.(nncopy_constructors)|
}.
Definition generic_source_observation_of_origin copy
 (origin : generic_copy_origin Σ owner md copy) : generic_source_observation copy.
Proof.
 refine {| gso_origin := origin;
    gso_view := generic_material_leaf_observation Σ owner md copy origin;
    gso_computed := eq_refl;
    gso_constructor_count := #|(gco_body _ _ _ _ origin).(ind_ctors)|;
    gso_count_source := eq_refl |}.
 exact (All2_length (gco_constructors _ _ _ _ origin)).
Defined.
Definition generic_compilation_source_observations (candidate : generic_compilation_candidate) :
 All (fun entry => generic_source_observation entry.2)
   (nested_numbered_constructors_copies candidate.(gcc_numbered)).
Proof.
 eapply All_impl; [exact (generic_compilation_material_captures candidate)|].
 intros entry [origin [external plan]].
 exact (generic_source_observation_of_origin _ origin).
Defined.
Context {gcc : GuardCheckerCorrect} (wfΣ : wf Σ).
Definition generic_compile_block :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 generic_block_positive Σ owner md -> generic_compilation_candidate.
Proof.
 intros scopes positive.
 destruct (generic_lexical_capture_block Σ wfΣ owner target md u protected scopes positive)
   as [expanded [numbered [[sources numbering] plans]]].
 assert (same : #|nested_block_constructor_sources md| = #|numbered|).
 { transitivity #|expanded|; [now apply All2_length in sources|].
   now apply nested_numbered_forest_length in numbering. }
 pose (material := generic_material_lexical_forest Σ wfΣ owner target md u protected
   expanded numbered 0 scopes sources numbering).
 pose proof (nested_compile_roots_total owner (abstract_ind_instance md) target u #|md.(ind_bodies)|
   (nested_calls_of_plans Σ owner target md u protected _ plans) _ numbered same
   (nested_calls_keys_cover _ _ (nested_calls_of_plans_keys Σ owner target md u protected _ plans))
   (nested_original_head_bindings owner (abstract_ind_instance md) target u #|md.(ind_bodies)|)) as roots_ready.
 pose proof (nested_emit_planned_forest_total Σ owner target md u protected numbered plans) as copies_ready.
 destruct (nested_compile_roots owner (abstract_ind_instance md) target u #|md.(ind_bodies)|
   (nested_calls_of_plans Σ owner target md u protected _ plans)
   (nested_original_head_bindings owner (abstract_ind_instance md) target u #|md.(ind_bodies)|)
   (nested_block_constructor_sources md) numbered) as [roots|] eqn:roots_done; [|discriminate].
 destruct (nested_emit_planned_copies Σ owner target md u protected _ plans) as [copies|] eqn:copies_done; [|discriminate].
 pose proof (nested_emit_recorded_forest_total Σ owner target md u protected numbered plans) as records_ready.
 destruct (nested_emit_recorded_forest Σ owner target md u protected numbered plans)
   as [records|] eqn:records_done; [|discriminate].
 assert (roots_length : #|nested_block_constructor_sources md| = #|roots|).
 { pose proof (nested_compile_roots_families _ _ _ _ _ _ _ _ _ _ roots_done) as families.
   apply (f_equal (@length nat)) in families. rw !length_map in families. symmetry; exact families. }
 pose proof (nested_compile_roots_result_spines _ _ _ _ _ _ _ _ _
   (nested_block_source_bounds md) roots_done) as roots_spines.
 pose proof (nested_record_originals_total md _ _ target u (nested_block_source_bounds md)
   roots_length roots_spines) as originals_ready.
 destruct (nested_record_originals md (nested_block_constructor_sources md) roots)
   as [original_records|] eqn:original_records_done; [|discriminate].
 exact {| gcc_expanded := expanded; gcc_numbered := numbered; gcc_sources := sources;
   gcc_numbering := numbering; gcc_plans := plans; gcc_material_plans := material; gcc_originals := roots; gcc_recorded_originals := original_records; gcc_copies := copies; gcc_recorded_copies := records;
   gcc_originals_computed := roots_done; gcc_original_records_computed := original_records_done; gcc_copies_computed := copies_done; gcc_records_computed := records_done |}.
Defined.
End Compilation.

Section Provenance.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool)
 (output : generic_compilation_candidate Σ owner target md u protected).
Definition generic_compiled_family_arities :=
 nested_original_family_arities owner target md u ++
 nested_planned_family_arities Σ owner target md u protected _ (gcc_plans _ _ _ _ _ _ output).
Theorem generic_compiled_family_ids :
 map fst generic_compiled_family_arities =
 seq 0 (#|md.(ind_bodies)| + nested_constructors_copy_count (gcc_expanded _ _ _ _ _ _ output)).
Proof.
 unfold generic_compiled_family_arities. rw map_app nested_original_family_ids nested_planned_family_ids.
 rw -(map_map fst (fun i => #|md.(ind_bodies)|+i)
   (nested_numbered_constructors_copies (gcc_numbered _ _ _ _ _ _ output))).
 rw (proj2 (proj2 nested_numbering_dense) _ _ _ _ (gcc_numbering _ _ _ _ _ _ output)) nested_map_add_seq Nat.add_0_r -seq_app.
 reflexivity.
Qed.
Theorem generic_compiled_family_ids_unique : NoDup (map fst generic_compiled_family_arities).
Proof. rw generic_compiled_family_ids. apply seq_NoDup. Qed.
Theorem generic_compiled_original_families :
 map fst (gcc_originals _ _ _ _ _ _ output) = map fst (nested_block_constructor_sources md).
Proof. eapply nested_compile_roots_families. exact (gcc_originals_computed _ _ _ _ _ _ output). Qed.
Theorem generic_compiled_copy_ids :
 map ncompiled_id (gcc_copies _ _ _ _ _ _ output) =
 map fst (nested_numbered_constructors_copies (gcc_numbered _ _ _ _ _ _ output)).
Proof. eapply nested_emit_copies_ids. exact (gcc_copies_computed _ _ _ _ _ _ output). Qed.
Theorem generic_compiled_copy_ids_unique : NoDup (map ncompiled_id (gcc_copies _ _ _ _ _ _ output)).
Proof. rw generic_compiled_copy_ids. eapply nested_numbered_copies_unique. exact (gcc_numbering _ _ _ _ _ _ output). Qed.
Theorem generic_compiled_original_conclusions :
 All (fun result => nested_result_spine (mkInd target result.1) u [] result.2)
   (gcc_originals _ _ _ _ _ _ output).
Proof.
 eapply nested_compile_roots_result_spines; [apply nested_block_source_bounds|].
 exact (gcc_originals_computed _ _ _ _ _ _ output).
Qed.
Theorem generic_compiled_copy_conclusions :
 All (nested_compiled_copy_conclusions target #|md.(ind_bodies)| u)
   (gcc_copies _ _ _ _ _ _ output).
Proof.
 eapply nested_emit_copies_conclusions. exact (gcc_copies_computed _ _ _ _ _ _ output).
Qed.
Theorem generic_compiled_records_metadata :
 All2 nested_record_copy_agrees (gcc_copies _ _ _ _ _ _ output)
   (gcc_recorded_copies _ _ _ _ _ _ output).
Proof.
 eapply nested_emit_recorded_copies_metadata.
 - exact (gcc_copies_computed _ _ _ _ _ _ output).
 - exact (gcc_records_computed _ _ _ _ _ _ output).
Qed.
Theorem generic_compiled_original_record_families :
 All2 (fun source record => record.(nrecord_family) = mkInd target source.1 /\
   record.(nrecord_instance) = u /\ (nrecord_body record).(cstr_name) = source.2.(cstr_name))
 (nested_block_constructor_sources md) (gcc_recorded_originals _ _ _ _ _ _ output).
Proof.
 eapply nested_record_originals_families.
 - symmetry; exact generic_compiled_original_families.
 - exact generic_compiled_original_conclusions.
 - exact (gcc_original_records_computed _ _ _ _ _ _ output).
Qed.
Theorem generic_compiled_original_record_arities
 (checked : on_inductive (lift_typing typing) Σ owner md) :
 All2 (fun source record => (nrecord_body record).(cstr_arity) = md.(ind_npars) + source.2.(cstr_arity))
 (nested_block_constructor_sources md) (gcc_recorded_originals _ _ _ _ _ _ output).
Proof.
 eapply nested_record_originals_arities.
 - exact generic_compiled_original_conclusions.
 - eapply nested_compiled_original_arities; [exact checked|
     exact (gcc_sources _ _ _ _ _ _ output)|exact (gcc_numbering _ _ _ _ _ _ output)|
     exact (gcc_originals_computed _ _ _ _ _ _ output)].
 - exact (gcc_original_records_computed _ _ _ _ _ _ output).
Qed.
End Provenance.

From MetaRocq.SetModel Require Import NestedExpansionNumbering.
Import MetaRocq.SetModel.Nested.NestedExpansionNumbering.NestedCaptureSourceScope.
Definition generic_compile_checked_block {cf : checker_flags} {gc : GuardChecker}
 {gcc : GuardCheckerCorrect} (base : global_env) (wfbase : wf base)
 (owner target : kername) (md : mutual_inductive_body) (u : Instance.t)
 (protected : nat -> nat -> bool)
 (fresh : fresh_global owner base.(declarations))
 (universes : on_udecl base.(universes) md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (base,md.(ind_universes)) owner md)
 (positive : generic_block_positive (base,md.(ind_universes)) owner md) :=
 generic_compile_block (base,md.(ind_universes)) owner target md u protected wfbase
   (nested_checked_constructor_scopes base wfbase owner md fresh universes checked) positive.
