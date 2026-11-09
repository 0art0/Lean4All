(* Distributed under the terms of the MIT license. *)
(** Restore shared parameters when assembling constructor and family records.
    Moving a type parameter into constructor fields can violate predicative
    universe bounds. This pass removes a certified common outer telescope from
    field/index metadata, while preserving the complete arity/constructor terms.
    The common-context and uniform-result premises are explicit: arbitrary
    capture plans need not contain all shared parameters. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCtxInst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedConstructorRecords NestedFamilyArity NestedCompiledConclusion NestedCompiledArity.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition nested_drop_shared_context (params Γ : context) := firstn (#|Γ| - #|params|) Γ.
Lemma nested_drop_shared_context_app params Δ :
 nested_drop_shared_context params (Δ ++ params) = Δ.
Proof.
 unfold nested_drop_shared_context. rw length_app Nat.add_sub firstn_app firstn_all Nat.sub_diag.
 cbn. now rw app_nil_r.
Qed.
Definition nested_restore_constructor_parameters params (ctor : constructor_body) :=
 let fields := nested_drop_shared_context params ctor.(cstr_args) in
 {| cstr_name := ctor.(cstr_name); cstr_args := fields;
    cstr_indices := skipn (context_assumptions params) ctor.(cstr_indices);
    cstr_arity := context_assumptions fields; cstr_type := ctor.(cstr_type) |}.
Lemma nested_restore_constructor_metadata params ctor fields indices :
 ctor.(cstr_args) = fields ++ params ->
 ctor.(cstr_indices) = to_extended_list_k params #|fields| ++ indices ->
 let restored := nested_restore_constructor_parameters params ctor in
 restored.(cstr_name) = ctor.(cstr_name) /\ restored.(cstr_type) = ctor.(cstr_type) /\
 restored.(cstr_args) = fields /\ restored.(cstr_indices) = indices /\
 restored.(cstr_arity) = context_assumptions fields.
Proof.
 intros args result. cbn zeta. unfold nested_restore_constructor_parameters.
 rw args nested_drop_shared_context_app result.
 rw -(to_extended_list_k_length params #|fields|) skipn_all_app.
 repeat split; reflexivity.
Qed.
Theorem nested_restore_constructor_reconstruction kn md family s ctor fields indices :
 ctor.(cstr_args) = fields ++ md.(ind_params) ->
 ctor.(cstr_indices) = to_extended_list_k md.(ind_params) #|fields| ++ indices ->
 ctor.(cstr_type) = it_mkProd_or_LetIn ctor.(cstr_args) s
   (tInd (mkInd kn family) (abstract_ind_instance md) ctor.(cstr_indices)) ->
 let restored := nested_restore_constructor_parameters md.(ind_params) ctor in
 restored.(cstr_type) = it_mkProd_or_LetIn md.(ind_params) (it_sort_of_prod restored.(cstr_args) s)
   (it_mkProd_or_LetIn restored.(cstr_args) s (cstr_concl kn md family restored)).
Proof.
 intros args result shape. cbn zeta.
 destruct (nested_restore_constructor_metadata _ _ _ _ args result) as [_ [same [fields_ok [indices_ok _]]]].
 rw same shape args result it_mkProd_or_LetIn_app.
 unfold cstr_concl. rw fields_ok indices_ok. reflexivity.
Qed.
Definition nested_shared_family params (source : one_inductive_body) (arity : nested_family_arity)
 (ctors : list nested_recorded_constructor) :=
 {| ind_name := source.(ind_name);
    ind_indices := nested_drop_shared_context params arity.(nfamily_indices);
    ind_sort := arity.(nfamily_sort); ind_type := arity.(nfamily_type);
    ind_type_sort := arity.(nfamily_type_sort); ind_kelim := source.(ind_kelim);
    ind_ctors := map (fun ctor => nested_restore_constructor_parameters params ctor.(nrecord_body)) ctors;
    ind_projs := []; ind_relevance := source.(ind_relevance) |}.
Lemma nested_shared_family_arity params source indices s ctors :
 let body := nested_shared_family params source (nested_make_family_arity (indices ++ params) s) ctors in
 body.(ind_indices) = indices /\
 body.(ind_type) = it_mkProd_or_LetIn params (it_sort_of_prod indices (Sort.super s))
   (it_mkProd_or_LetIn indices (Sort.super s) (tSort s)) /\
 body.(ind_type_sort) = it_sort_of_prod params (it_sort_of_prod indices (Sort.super s)).
Proof.
 cbn [nested_shared_family nested_make_family_arity ind_indices ind_type ind_type_sort nfamily_indices nfamily_sort nfamily_type nfamily_type_sort].
 rw nested_drop_shared_context_app it_mkProd_or_LetIn_app it_sort_of_prod_app. repeat split; reflexivity.
Qed.
Definition nested_shared_block finite universes params bodies :=
 {| ind_finite := finite; ind_npars := context_assumptions params; ind_npars_rec := context_assumptions params; ind_params := params;
    ind_bodies := bodies; ind_universes := universes; ind_variance := None |}.
Lemma nested_shared_block_parameters finite universes params bodies :
 (nested_shared_block finite universes params bodies).(ind_params) = params /\
 (nested_shared_block finite universes params bodies).(ind_npars) = context_assumptions params.
Proof. split; reflexivity. Qed.

(** The existing copy-result invariant supplies uniformity automatically when
    its capture context has the shared parameters as its outer segment. *)
Theorem nested_record_capture_parameter_layout params locals ind u name s t output :
 All (fun d => d.(decl_body) = None) (locals ++ params) ->
 nested_result_spine ind u (map tRel (List.rev (seq 0 #|locals ++ params|))) t ->
 nested_record_constructor name (locals ++ params) s t = Some output ->
 exists fields indices,
 (nrecord_body output).(cstr_args) = fields ++ params /\
 (nrecord_body output).(cstr_indices) = to_extended_list_k params #|fields| ++ indices.
Proof.
 intros assumptions spine recorded.
 destruct (nested_capture_uniform_conclusion _ _ _ _ assumptions spine) as [suffix conclusion].
 assert (field_count : #|nested_spine_fields t| = nested_telescope_arity t).
 { rw -(nested_spine_field_count _ _ _ _ spine).
   symmetry. apply nested_assumptions_count, nested_spine_fields_assumptions. }
 unfold nested_record_constructor in recorded. rw conclusion in recorded.
 inversion recorded; subst output. cbn [nrecord_body cstr_args cstr_indices].
 exists (nested_spine_fields t ++ locals), (to_extended_list_k locals (nested_telescope_arity t) ++ suffix).
 split; [now rw app_assoc|].
 rw (to_extended_list_k_app_ctx params locals (nested_telescope_arity t)).
 rw length_app field_count app_assoc.
 now replace (#|locals| + nested_telescope_arity t) with (nested_telescope_arity t + #|locals|) by lia.
Qed.
