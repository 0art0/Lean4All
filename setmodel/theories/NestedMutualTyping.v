(* Distributed under the terms of the MIT license. *)
(** Typing of assembled specialization declarations. Local field judgments
    are explicit; there is no assumption that a generated declaration is
    already well typed. The source-parameter theorem removes a typed parameter
    substitution while keeping the capture context. It works in one fixed
    environment and does not establish the source-to-target environment map. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAnnotatedSpine
 PCUICSubslet PCUICSubstitution PCUICWfUniverses PCUICGuardSpecification PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations NestedCapturePruning.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Local.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Inductive nested_binders_typed (Γ : context) : list nested_binder -> Type :=
| nbt_nil : wf_local Σ Γ -> nested_binders_typed Γ []
| nbt_cons b bs : lift_typing typing Σ Γ (j_vass_s b.(nb_name) b.(nb_type) b.(nb_sort)) ->
    nested_binders_typed (nested_binder_decl b :: Γ) bs -> nested_binders_typed Γ (b :: bs).
Lemma nested_binders_product_typed Γ bs s t :
 nested_binders_typed Γ bs ->
 typing Σ (nested_binders_context bs ++ Γ) t (tSort s) ->
 typing Σ Γ (nested_binders_product bs s t) (tSort (nested_binders_sort bs s)).
Proof.
 intro h. induction h; cbn; [intro ht; exact ht|]. intro ht.
 apply type_Prod; [assumption|]. apply IHh.
 unfold nested_binders_context in ht. cbn in ht. now rw -app_assoc in ht.
Qed.

Inductive nested_constructor_typed target u originals result s (Γ : context) : nested_constructor_view -> Type :=
| nct_result args : typing Σ Γ (tInd (mkInd target result) u args) (tSort s) ->
    nested_constructor_typed target u originals result s Γ (ncv_result args)
| nct_argument na sA sB field rest :
    lift_typing typing Σ Γ (j_vass_s na (nested_field_target target u originals field) sA) ->
    nested_constructor_typed target u originals result s
      (vass na sA (nested_field_target target u originals field) :: Γ) rest ->
    nested_constructor_typed target u originals result s Γ (ncv_argument na sA sB field rest).
Theorem nested_constructor_canonical_typed target u originals result s Γ view :
 nested_constructor_typed target u originals result s Γ view ->
 typing Σ Γ (nested_constructor_target target u originals result (nested_constructor_canonical s view))
   (tSort (nested_constructor_sort s view)).
Proof. induction 1; cbn; [assumption|now apply type_Prod]. Qed.
Theorem nested_declaration_constructor_typed target u originals params result s ctor :
 nested_binders_typed [] params ->
 nested_constructor_typed target u originals result s (nested_binders_context params) ctor.2 ->
 typing Σ [] (cstr_type (nested_declaration_constructor target u originals params result s ctor))
 (tSort (it_sort_of_prod (nested_binders_context params)
   (it_sort_of_prod (cstr_args (nested_declaration_constructor target u originals params result s ctor)) s))).
Proof.
 intros hp hc. cbn [nested_declaration_constructor cstr_type cstr_args].
 rw nested_parameters_prepend_type -nested_binders_sort_correct -(nested_constructor_sort_correct target u originals).
 apply nested_binders_product_typed; [exact hp|]. rw app_nil_r.
 exact (nested_constructor_canonical_typed _ _ _ _ _ _ _ hc).
Qed.

(** A result leaf is supplied by the ordinary saturated-inductive typing rule;
    its argument telescope is the generated declaration's actual telescope. *)
Lemma nested_constructor_result_typed target u originals result Γ md body args :
 wf_local Σ Γ -> declared_inductive Σ (mkInd target result) md body ->
 consistent_instance_ext Σ md.(ind_universes) u ->
 ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md body u)) ->
 nested_constructor_typed target u originals result (body.(ind_sort)@[u]) Γ (ncv_result args).
Proof. intros hw hd hu ha. constructor. eapply type_Ind; [exact hw|..]; eassumption. Qed.
End Local.

Section Instantiation.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ).

Theorem nested_declaration_arity_typed target u originals params result view :
 wf_local Σ (nested_binders_context (params ++ view.(nbv_captures) ++ view.(nbv_indices))) ->
 wf_sort Σ view.(nbv_sort) ->
 typing Σ [] (ind_type (nested_declaration_body target u originals params result view))
   (tSort (ind_type_sort (nested_declaration_body target u originals params result view))).
Proof.
 intros hctx hs. rw nested_declaration_body_arity nested_declaration_body_sort.
 apply (type_annotated_prod (wfΣ := wfΣ)). apply (type_annotated_prod (wfΣ := wfΣ)).
 apply type_Sort; [apply wf_local_c_of_wf_local|exact hs].
 unfold nested_body_indices. rw /nested_binders_context map_app List.rev_app_distr in hctx.
 change (wf_local Σ (nested_binders_context (nbv_captures view ++ nbv_indices view) ++ (nested_binders_context params ++ []))).
 now rw app_nil_r.
Qed.

(** Original parameter/index contexts are already expressed beneath the
    common parameters and captures. No injectivity is required of the actual
    parameter substitution. Capture/index nonrecursion is a separate syntactic
    certificate, not a consequence of typing. *)
Theorem nested_declaration_specialized_arity_typed target u originals params result view
 formal_parameters original_indices actual_parameters :
 subslet Σ (nested_binders_context (params ++ view.(nbv_captures))) actual_parameters formal_parameters ->
 wf_local Σ (nested_binders_context (params ++ view.(nbv_captures)) ,,, formal_parameters ,,, original_indices) ->
 nested_binders_context view.(nbv_indices) = subst_context actual_parameters 0 original_indices ->
 wf_sort Σ view.(nbv_sort) ->
 typing Σ [] (ind_type (nested_declaration_body target u originals params result view))
   (tSort (ind_type_sort (nested_declaration_body target u originals params result view))).
Proof.
 intros actual typed indices hs. apply nested_declaration_arity_typed; [|exact hs].
 pose proof (substitution_wf_local (wfΣ := wfΣ) actual typed) as specialized.
 rw !nested_binders_context_app indices.
 rw nested_binders_context_app in specialized.
 change (wf_local Σ (subst_context actual_parameters 0 original_indices ++
   (nested_binders_context (nbv_captures view) ++ nested_binders_context params))) in specialized.
 now rw -app_assoc.
Qed.
End Instantiation.

(** Typing of the input implies pruning can run. This does not yet establish
    typing of the compressed context or terms. *)
Theorem nested_typed_capture_prune_total {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (wfΣ : wf Σ.1) Γ roots protected :
 wf_local Σ Γ -> All (fun t => ∑ A, typing Σ Γ t A) roots ->
 ∑ mask, capture_prune Γ roots protected = Some mask.
Proof.
 intros context_ok roots_ok. apply capture_prune_total.
 - exact (closed_wf_local wfΣ context_ok).
 - apply All_forallb. eapply All_impl; [exact roots_ok|].
   intros t [A typed]. exact (subject_closed (wfΣ := wfΣ) typed).
Qed.
