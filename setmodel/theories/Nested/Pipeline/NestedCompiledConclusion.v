(* Distributed under the terms of the MIT license. *)
(** Emitted constructor conclusions use the assigned family and carry captures
    uniformly, in declaration order, through every constructor binder. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
 PCUICSigmaCalculus PCUICTyping PCUICClosed.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCompiledArity NestedNumberedCompilation
 NestedExpansionNumbering NestedCapturePruning
 NestedGenericHeadCaptures NestedGenericCopyCaptures.
Import MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.Pipeline.NestedGenericHeadCaptures.NestedLexicalHeadBindings MetaRocq.SetModel.Nested.Pipeline.NestedGenericCopyCaptures.NestedCaptureBinders.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Inductive nested_result_spine (ind : inductive) (u : Instance.t) : list term -> term -> Type :=
| nrs_result prefix args : nested_result_spine ind u prefix (tInd ind u (prefix ++ args))
| nrs_product prefix na sA sB A B :
  nested_result_spine ind u (map (lift0 1) prefix) B ->
  nested_result_spine ind u prefix (tProd na sA sB A B).

Lemma nested_result_spine_rename ind u prefix t f : nested_result_spine ind u prefix t ->
 nested_result_spine ind u (map (rename f) prefix) (rename f t).
Proof.
 intro spine. induction spine in f |- *; cbn.
 - rw map_app. constructor.
 - constructor. specialize (IHspine (shiftn 1 f)).
   replace (map (rename (shiftn 1 f)) (map (lift0 1) prefix)) with
     (map (lift0 1) (map (rename f) prefix)) in IHspine.
   + exact IHspine.
   + rw !map_map. apply map_ext. intro x. symmetry. apply rename_shiftn.
Qed.

Lemma nested_compiled_result_spine target u originals table bindings result instance head c t :
 nested_head_lookup bindings result instance = Some head ->
 nested_compile_numbered_constructor target u originals table bindings result instance c = Some t ->
 nested_result_spine head.(nht_inductive) head.(nht_instance) head.(nht_prefix) t.
Proof.
 induction c as [args|na sA sB A B IH] in bindings,head,t |- *; intros lookup compiled; cbn in compiled.
 - unfold nested_compile_term in compiled. cbn [nested_translate_heads nested_lift_head_translation] in compiled.
   unfold nested_lift_head_translation in compiled. rw lookup in compiled. cbn [option_map] in compiled. unfold nested_lift_head_target in compiled. cbn -[List.map] in compiled.
   rw map_lift0 in compiled. inversion compiled; subst. constructor.
 - destruct (nested_compile_numbered_field target u originals table bindings A); [|discriminate].
   destruct (nested_compile_numbered_constructor target u originals table (nested_lift_head_bindings 1 bindings)
     result instance B) eqn:tail; [|discriminate].
   inversion compiled; subst. constructor.
   exact (IH (nested_lift_head_bindings 1 bindings) (nested_lift_head_target 1 head) _
     ltac:(rw nested_lift_head_lookup lookup; reflexivity) tail).
Qed.

Lemma nested_compiled_result_spines target u originals table bindings result instance head cs output :
 nested_head_lookup bindings result instance = Some head ->
 nested_compile_numbered_constructors target u originals table bindings result instance cs = Some output ->
 All (nested_result_spine head.(nht_inductive) head.(nht_instance) head.(nht_prefix)) output.
Proof.
 intro lookup. induction cs as [|c cs IH] in output |- *; cbn.
 - inversion 1; constructor.
 - destruct (nested_compile_numbered_constructor target u originals table bindings result instance c) eqn:first;
   destruct (nested_compile_numbered_constructors target u originals table bindings result instance cs) eqn:rest;
   try discriminate. inversion 1; subst. constructor.
   + eapply nested_compiled_result_spine; eassumption.
   + now apply IH.
Qed.

Section Copies.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Lemma nested_emit_copy_result_spines table entry plan output :
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 All (nested_result_spine (mkInd target (#|md.(ind_bodies)| + entry.1)) u
     (map tRel (List.rev (seq 0 #|output.(ncompiled_captures)|)))) output.(ncompiled_constructors).
Proof.
 destruct plan as [origin [external [mask computed certified]]]. unfold nested_emit_copy. cbn.
 destruct (nested_compile_numbered_constructors _ _ _ _ _ _ _ _) as [raw|] eqn:compiled; [|discriminate].
 inversion 1; subst. cbn.
 pose proof (capture_prune_valid _ _ _ _ computed) as valid.
 move/andP: valid=> [/andP [dependencies _] _].
 rw (capture_context_length _ _ (capture_dependencies_length _ _ dependencies)).
 apply All_map. eapply All_impl.
 - exact (nested_compiled_result_spines _ _ _ _ _ _ _ _ _ _
     (nested_self_head_lookup _ _ _ _ _) compiled).
 - intros t spine. unfold capture_term.
   pose proof (nested_result_spine_rename _ _ _ _ (capture_down mask) spine) as renamed.
   change (nested_result_spine (mkInd target (#|md.(ind_bodies)| + entry.1)) u
     (map (capture_term mask) (nested_capture_arguments mask))
     (rename (capture_down mask) t)) in renamed.
   now rw nested_capture_arguments_compress in renamed.
Qed.
End Copies.

Fixpoint nested_spine_conclusion (t : term) : term :=
 match t with tProd _ _ _ _ B => nested_spine_conclusion B | _ => t end.
Lemma nested_result_spine_conclusion ind u prefix t : nested_result_spine ind u prefix t ->
 exists args, nested_spine_conclusion t =
   tInd ind u (map (lift0 (nested_telescope_arity t)) prefix ++ args).
Proof.
 induction 1 as [prefix args|prefix na sA sB A B spine [args IH]].
 - exists args. cbn [nested_spine_conclusion nested_telescope_arity]. now rw map_lift0.
 - exists args. cbn [nested_spine_conclusion nested_telescope_arity]. rw IH !map_map.
   f_equal. f_equal. apply map_ext. intro x.
   rw (simpl_lift x 1 0 (nested_telescope_arity B) 0 ltac:(lia) ltac:(lia)).
   now replace (nested_telescope_arity B + 1) with (S (nested_telescope_arity B)) by lia.
Qed.

Lemma nested_assumptions_extended Γ k : All (fun d => d.(decl_body) = None) Γ ->
 to_extended_list_k Γ k = map tRel (List.rev (seq k #|Γ|)).
Proof.
 intro assumptions. unfold to_extended_list_k. rw reln_alt_eq app_nil_r.
 induction assumptions as [|[na [b|] A s] Γ none tail IH] in k |- *; cbn in *; try discriminate.
 - reflexivity.
 - rw IH map_app Nat.add_1_r. reflexivity.
Qed.
Lemma nested_capture_uniform_conclusion ind u Γ t :
 All (fun d => d.(decl_body) = None) Γ ->
 nested_result_spine ind u (map tRel (List.rev (seq 0 #|Γ|))) t ->
 exists args, nested_spine_conclusion t =
   tInd ind u (to_extended_list_k Γ (nested_telescope_arity t) ++ args).
Proof.
 intros assumptions spine. destruct (nested_result_spine_conclusion _ _ _ _ spine) as [args conclusion].
 exists args. replace (nested_telescope_arity t) with (nested_telescope_arity t + 0) at 1 by lia.
 rw lift_to_extended_list_k (nested_assumptions_extended _ _ assumptions). exact conclusion.
Qed.

Section UniformCopies.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Lemma nested_emit_copy_capture_assumptions table entry plan output :
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 All (fun d => d.(decl_body) = None) output.(ncompiled_captures).
Proof.
 destruct plan as [origin [external [mask computed certified]]]. unfold nested_emit_copy. cbn.
 destruct (nested_compile_numbered_constructors _ _ _ _ _ _ _ _); [|discriminate].
 inversion 1; subst. cbn. apply capture_context_assumptions_only.
 exact (gco_context_assumptions _ _ _ _ origin).
Qed.
Theorem nested_emit_copy_uniform_conclusions table entry plan output :
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 All (fun t => exists args, nested_spine_conclusion t =
   tInd (mkInd target (#|md.(ind_bodies)| + entry.1)) u
    (to_extended_list_k output.(ncompiled_captures) (nested_telescope_arity t) ++ args))
   output.(ncompiled_constructors).
Proof.
 intro emitted. eapply All_impl.
 - exact (nested_emit_copy_result_spines Σ owner target md u protected _ _ _ _ emitted).
 - intros t spine. eapply nested_capture_uniform_conclusion; [|exact spine].
   exact (nested_emit_copy_capture_assumptions _ _ _ _ emitted).
Qed.
Theorem nested_emit_copy_uniform_arguments table entry plan output :
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 All (fun t => forall args,
   nested_spine_conclusion t = tInd (mkInd target (#|md.(ind_bodies)| + entry.1)) u args ->
   args = to_extended_list_k output.(ncompiled_captures) (nested_telescope_arity t) ++
     skipn #|output.(ncompiled_captures)| args) output.(ncompiled_constructors).
Proof.
 intro emitted. eapply All_impl.
 - exact (nested_emit_copy_uniform_conclusions _ _ _ _ emitted).
 - intros t [suffix conclusion] args found. rw conclusion in found. inversion found; subst.
   assert (prefix_length : #|to_extended_list_k output.(ncompiled_captures) (nested_telescope_arity t)| =
     #|output.(ncompiled_captures)|).
   { rw to_extended_list_k_length. apply nested_assumptions_count.
     exact (nested_emit_copy_capture_assumptions _ _ _ _ emitted). }
   rw -prefix_length skipn_all_app. reflexivity.
Qed.
End UniformCopies.

Lemma nested_block_source_bounds md :
 All (fun source => source.1 < #|md.(ind_bodies)|) (nested_block_constructor_sources md).
Proof.
 unfold nested_block_constructor_sources, mapi.
 assert (bounded : forall bodies start,
   All (fun source : nat * constructor_body => start <= source.1 < start + #|bodies|)
   (concat (mapi_rec (fun i body => map (fun cd => (i,cd)) body.(ind_ctors)) bodies start))).
 { induction bodies as [|body bodies IH]; intro start; cbn; [constructor|].
   apply All_app_inv.
   - apply All_map. eapply All_impl; [apply All_True|]. intros cd _. cbn. lia.
   - eapply All_impl; [apply IH|]. intros source bounds. cbn in *. lia. }
 eapply All_impl; [apply bounded|]. intros source bounds. cbn in *. lia.
Qed.
Lemma nested_compile_roots_result_spines owner instance target u originals table sources cs output :
 All (fun source => source.1 < originals) sources ->
 nested_compile_roots owner instance target u originals table
   (nested_original_head_bindings owner instance target u originals) sources cs = Some output ->
 All (fun result => nested_result_spine (mkInd target result.1) u [] result.2) output.
Proof.
 intro bounded. induction bounded as [|source sources bound bounds IH] in cs,output |- *;
   destruct cs as [|c cs]; cbn; try discriminate.
 - inversion 1; constructor.
 - destruct (nested_compile_numbered_constructor _ _ _ _ _ _ _ _) eqn:first; [|discriminate].
   destruct (nested_compile_roots _ _ _ _ _ _ _ _ _) eqn:rest; try discriminate.
   inversion 1; subst. constructor.
   + eapply nested_compiled_result_spine with
       (head := {| nht_inductive := mkInd target source.1; nht_instance := u; nht_prefix := [] |}); [|exact first].
     exact (nested_original_head_lookup _ _ _ _ _ _ bound).
   + now apply (IH cs).
Qed.

Definition nested_compiled_copy_conclusions target originals u output :=
 All (fun t => exists args, nested_spine_conclusion t =
   tInd (mkInd target (originals + output.(ncompiled_id))) u
     (to_extended_list_k output.(ncompiled_captures) (nested_telescope_arity t) ++ args))
   output.(ncompiled_constructors).
Lemma nested_emit_copies_conclusions {cf : checker_flags} {gc : GuardChecker}
 Σ owner target md u protected table entries plans output :
 nested_emit_copies Σ owner target md u protected table entries plans = Some output ->
 All (nested_compiled_copy_conclusions target #|md.(ind_bodies)| u) output.
Proof.
 induction plans as [|entry rest plan plans IH] in output |- *; cbn.
 - inversion 1; constructor.
 - destruct (nested_emit_copy _ _ _ _ _ _ _ _ _) eqn:first; [|discriminate].
   destruct (nested_emit_copies _ _ _ _ _ _ _ _ _) eqn:tail; try discriminate.
   inversion 1; subst. constructor.
   + unfold nested_compiled_copy_conclusions.
     rw (nested_emit_copy_id _ _ _ _ _ _ _ _ _ _ first).
     exact (nested_emit_copy_uniform_conclusions _ _ _ _ _ _ _ _ _ _ first).
   + now apply IH.
Qed.
