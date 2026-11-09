(* Distributed under the terms of the MIT license. *)
(** Record original constructors in the parameter-free specialized block.
    Their former shared parameters remain explicit fields and result indices.
    The original parameter count is therefore their semantic erasure prefix.
    This pass establishes metadata, not generated typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAstUtils PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedConstructorRecords NestedCompiledConclusion
 NestedCompiledArity NestedNumberedCompilation NestedExpansionNumbering NestedGenericExpansion.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Fixpoint nested_record_originals (md : mutual_inductive_body)
 (sources : list (nat * constructor_body)) (compiled : list (nat * term)) :=
 match sources,compiled with
 | [],[] => Some []
 | source::sources,result::compiled =>
   match nth_error md.(ind_bodies) source.1 with
   | Some body =>
     match nested_record_constructor source.2.(cstr_name) [] body.(ind_sort) result.2,
       nested_record_originals md sources compiled with
     | Some record,Some rest => Some (record::rest)
     | _,_ => None
     end
   | None => None
   end
 | _,_ => None
 end.
Lemma nested_record_originals_total md sources compiled target u :
 All (fun source => source.1 < #|md.(ind_bodies)|) sources ->
 #|sources| = #|compiled| ->
 All (fun result => nested_result_spine (mkInd target result.1) u [] result.2) compiled ->
 isSome (nested_record_originals md sources compiled).
Proof.
 intro bounds. induction bounds as [|source sources bound bounds IH] in compiled |- *;
 destruct compiled as [|result compiled]; cbn; try discriminate.
 - reflexivity.
 - intros same spines. inversion spines; subst.
   destruct (nth_error (ind_bodies md) source.1) eqn:body.
   + pose proof (nested_record_constructor_total _ _ _ _ source.2.(cstr_name) [] o.(ind_sort) ltac:(eassumption)) as ready.
     pose proof (IH compiled ltac:(congruence) ltac:(assumption)) as rest.
     destruct (nested_record_constructor _ _ _ _); destruct (nested_record_originals _ _ _);
       cbn in *; assumption || reflexivity.
   + apply nth_error_None in body. lia.
Qed.
Definition nested_original_record md (pair : (nat * constructor_body) * (nat * term)) record :=
 ∑ body, (nth_error md.(ind_bodies) pair.1.1 = Some body) ×
 nested_record_constructor pair.1.2.(cstr_name) [] body.(ind_sort) pair.2.2 = Some record.
Lemma nested_record_originals_provenance md sources compiled records :
 nested_record_originals md sources compiled = Some records ->
 #|sources| = #|records| /\ #|compiled| = #|records|.
Proof.
 induction sources as [|source sources IH] in compiled,records |- *;
 destruct compiled; cbn; try discriminate.
 - inversion 1; subst. auto.
 - destruct (nth_error _ _); [|discriminate].
   destruct (nested_record_constructor _ _ _ _); [|discriminate].
   destruct (nested_record_originals _ _ _) eqn:rest; [|discriminate].
   inversion 1; subst. destruct (IH _ _ rest). cbn. split; congruence.
Qed.
Lemma nested_record_originals_records md sources compiled records :
 nested_record_originals md sources compiled = Some records ->
 All2 (nested_original_record md) (combine sources compiled) records.
Proof.
 induction sources as [|source sources IH] in compiled,records |- *;
 destruct compiled; cbn; try discriminate.
 - inversion 1; subst. constructor.
 - destruct (nth_error _ _) eqn:body; [|discriminate].
   destruct (nested_record_constructor _ _ _ _) eqn:first; [|discriminate].
   destruct (nested_record_originals _ _ _) eqn:rest; [|discriminate].
   inversion 1; subst. constructor.
   + exists o. split; assumption.
   + now apply IH.
Qed.
Lemma nested_record_originals_families md sources compiled records target u :
 map fst sources = map fst compiled ->
 All (fun result => nested_result_spine (mkInd target result.1) u [] result.2) compiled ->
 nested_record_originals md sources compiled = Some records ->
 All2 (fun source record => record.(nrecord_family) = mkInd target source.1 /\
   record.(nrecord_instance) = u /\ (nrecord_body record).(cstr_name) = source.2.(cstr_name)) sources records.
Proof.
 induction sources as [|source sources IH] in compiled,records |- *;
 destruct compiled as [|result compiled]; cbn; try discriminate.
 - intros _ _ same. inversion same; subst. constructor.
 - intros families spines. inversion families. inversion spines; subst.
   destruct (nth_error _ _) eqn:body; [|discriminate].
   destruct (nested_record_constructor _ _ _ _) eqn:first; [|discriminate].
   destruct (nested_record_originals _ _ _) eqn:rest; [|discriminate].
   inversion 1; subst. constructor.
   + pose proof (nested_record_constructor_family _ _ _ _ _ _ _ _ ltac:(eassumption) first) as [family instance].
     destruct (nested_record_constructor_shape _ _ _ _ _ first) as [name _].
     repeat split; congruence.
   + eapply IH; eassumption || reflexivity.
Qed.

From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
Lemma nested_block_sources_all P bodies start :
 Alli (fun i body => All (fun cd => P (i,cd)) body.(ind_ctors)) start bodies ->
 All P (List.concat (mapi_rec (fun i body => map (fun cd => (i,cd)) body.(ind_ctors)) bodies start)).
Proof.
 induction 1; cbn; [constructor|]. apply All_app_inv; [apply All_map; assumption|assumption].
Qed.
Lemma nested_checked_original_metadata {cf : checker_flags} {gc : GuardChecker} Σ owner md :
 on_inductive (lift_typing typing) Σ owner md ->
 All (fun source =>
  nested_constructor_telescope (mkInd owner source.1) source.2.(cstr_type) ×
  (nested_telescope_arity source.2.(cstr_type) = md.(ind_npars) + source.2.(cstr_arity)))
 (nested_block_constructor_sources md).
Proof.
 intro checked. unfold nested_block_constructor_sources. apply nested_block_sources_all.
 eapply Alli_impl; [exact (onInductives checked)|]. intros i body formed.
 eapply All2_All_left; [exact (onConstructors formed)|]. intros cd sorts constructor.
 rw (cstr_eq constructor). split.
 - repeat apply nested_constructor_telescope_products. unfold cstr_concl. constructor.
 - rw !nested_arity_products. unfold cstr_concl. cbn.
   rw (onNpars checked) (cstr_args_length constructor). lia.
Qed.
Lemma nested_compile_roots_arities owner instance target u originals table bindings sources cs output :
 nested_compile_roots owner instance target u originals table bindings sources cs = Some output ->
 All2 (fun c result => nested_telescope_arity result.2 = nested_numbered_arity c) cs output.
Proof.
 induction sources as [|source sources IH] in cs,output |- *; destruct cs; cbn; try discriminate.
 - inversion 1; subst. constructor.
 - destruct (nested_compile_numbered_constructor _ _ _ _ _ _ _ _) eqn:first; [|discriminate].
   destruct (nested_compile_roots _ _ _ _ _ _ _ _ _) eqn:rest; [|discriminate].
   inversion 1; subst. constructor.
   + eapply nested_compiled_constructor_arity; exact first.
   + eapply IH; exact rest.
Qed.
Lemma nested_numbered_forest_arities bindings next expanded numbered :
 nested_constructors_numbering bindings next expanded numbered ->
 All2 (fun c result => nested_numbered_arity result = nested_expanded_arity c) expanded numbered.
Proof. induction 1; constructor; [eapply nested_numbering_arity; eassumption|assumption]. Qed.
Theorem nested_compiled_original_arities {cf : checker_flags} {gc : GuardChecker}
 Σ owner md expanded numbered target u table bindings output :
 on_inductive (lift_typing typing) Σ owner md ->
 All2 (fun source c => generic_container_expansion Σ owner md [] []
   (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
   (nested_block_constructor_sources md) expanded ->
 nested_constructors_numbering [] 0 expanded numbered ->
 nested_compile_roots owner (abstract_ind_instance md) target u #|md.(ind_bodies)| table bindings
   (nested_block_constructor_sources md) numbered = Some output ->
 All2 (fun source result => nested_telescope_arity result.2 = md.(ind_npars) + source.2.(cstr_arity))
   (nested_block_constructor_sources md) output.
Proof.
 intros checked expansions numbering compiled.
 pose proof (All2_All_mix_left (nested_checked_original_metadata _ _ _ checked) expansions) as initial.
 assert (expanded_counts : All2 (fun source c => nested_expanded_arity c = md.(ind_npars) + source.2.(cstr_arity))
   (nested_block_constructor_sources md) expanded).
 { eapply All2_impl; [exact initial|]. intros source c [[shape count] expansion].
   rw (nested_generic_expansion_arity _ _ _ _ _ _ _ _ _ expansion shape). exact count. }
 pose proof (nested_numbered_forest_arities _ _ _ _ numbering) as numbered_counts.
 pose proof (nested_compile_roots_arities _ _ _ _ _ _ _ _ _ _ compiled) as compiled_counts.
 assert (numbered_source : All2 (fun source c => nested_numbered_arity c = md.(ind_npars) + source.2.(cstr_arity))
   (nested_block_constructor_sources md) numbered).
 { eapply All2_All2_All2; [exact expanded_counts|exact numbered_counts|]. intros x y z e1 e2. congruence. }
 eapply All2_All2_All2; [exact numbered_source|exact compiled_counts|]. intros x y z e1 e2. congruence.
Qed.

Lemma nested_record_originals_arities md sources compiled records target u :
 All (fun result => nested_result_spine (mkInd target result.1) u [] result.2) compiled ->
 All2 (fun source result => nested_telescope_arity result.2 = md.(ind_npars) + source.2.(cstr_arity)) sources compiled ->
 nested_record_originals md sources compiled = Some records ->
 All2 (fun source record => (nrecord_body record).(cstr_arity) = md.(ind_npars) + source.2.(cstr_arity)) sources records.
Proof.
 intros spines counts. induction counts as [|source result sources compiled count counts IH] in records,spines |- *; cbn.
 - inversion 1; subst. constructor.
 - inversion spines; subst.
   destruct (nth_error _ _); [|discriminate].
   destruct (nested_record_constructor _ _ _ _) eqn:first; [|discriminate].
   destruct (nested_record_originals _ _ _) eqn:rest; [|discriminate].
   inversion 1; subst. constructor.
   + pose proof (nested_record_constructor_arity _ _ _ _ _ _ _ _ ltac:(eassumption) first) as arity.
     cbn in arity. congruence.
   + eapply IH; eassumption || reflexivity.
Qed.
