(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICAnnotatedSpine.
Require MetaRocq.PCUIC.PCUICSubslet MetaRocq.PCUIC.PCUICSubstitution MetaRocq.PCUIC.PCUICWfUniverses.
Require MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.Typing.PCUICClosedTyp.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedCapturePruning Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

(* ---- run 212: merged from NestedMutualTyping.v ---- *)
Module NestedMutualTyping.
(** Typing of assembled specialization declarations. Local field judgments
    are explicit; there is no assumption that a generated declaration is
    already well typed. The source-parameter theorem removes a typed parameter
    substitution while keeping the capture context. It works in one fixed
    environment and does not establish the source-to-target environment map. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICAnnotatedSpine MetaRocq.PCUIC.PCUICSubslet MetaRocq.PCUIC.PCUICSubstitution MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.Typing.PCUICClosedTyp.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedCapturePruning.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Section Local.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Inductive nested_binders_typed (Γ : context) : list nested_binder -> Type :=
| nbt_nil : wf_local Σ Γ -> nested_binders_typed Γ []
| nbt_cons b bs : lift_typing typing Σ Γ (j_vass_s b.(nb_name) b.(nb_type) b.(nb_sort)) ->
    nested_binders_typed (nested_binder_decl b :: Γ) bs -> nested_binders_typed Γ (b :: bs).
Lemma nested_binders_product_typed Γ bs s t :
 nested_binders_typed Γ bs ->
 Σ ⨾ (nested_binders_context bs ++ Γ) ⊢ t : tSort s ->
 Σ ⨾ Γ ⊢ nested_binders_product bs s t : tSort (nested_binders_sort bs s).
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
 Σ ⨾ Γ ⊢ nested_constructor_target target u originals result (nested_constructor_canonical s view) :
   tSort (nested_constructor_sort s view).
Proof. induction 1; cbn; [assumption|now apply type_Prod]. Qed.
Theorem nested_declaration_constructor_typed target u originals params result s ctor :
 nested_binders_typed [] params ->
 nested_constructor_typed target u originals result s (nested_binders_context params) ctor.2 ->
 Σ ⨾ [] ⊢ cstr_type (nested_declaration_constructor target u originals params result s ctor) :
 tSort (it_sort_of_prod (nested_binders_context params)
   (it_sort_of_prod (cstr_args (nested_declaration_constructor target u originals params result s ctor)) s)).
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
 Σ ⨾ [] ⊢ ind_type (nested_declaration_body target u originals params result view) :
   tSort (ind_type_sort (nested_declaration_body target u originals params result view)).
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
 Σ ⨾ [] ⊢ ind_type (nested_declaration_body target u originals params result view) :
   tSort (ind_type_sort (nested_declaration_body target u originals params result view)).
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
 wf_local Σ Γ -> All (fun t => ∑ A, Σ ⨾ Γ ⊢ t : A) roots ->
 ∑ mask, capture_prune Γ roots protected = Some mask.
Proof.
 intros context_ok roots_ok. apply capture_prune_total.
 - exact (closed_wf_local wfΣ context_ok).
 - apply All_forallb. eapply All_impl; [exact roots_ok|].
   intros t [A typed]. exact (subject_closed (wfΣ := wfΣ) typed).
Qed.
End NestedMutualTyping.

(* ---- run 212: host file NestedMutualChecking.v ---- *)
(** Full declaration checking for assembled specialization views. The inputs
    are local typing, index, universe and relevance certificates. In particular
    no [on_constructor] or [on_inductive] certificate for the output is assumed.
    Producing these inputs from an arbitrary nested source remains separate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations.
Import NestedMutualChecking.NestedMutualTyping.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Fixpoint nested_constructor_universes view : list sort :=
 match view with
 | ncv_result _ => []
 | ncv_argument _ sA _ _ rest => nested_constructor_universes rest ++ [sA]
 end.

Lemma nested_product_relevance sA sB :
 relevance_of_sort (Sort.sort_of_product sA sB) = relevance_of_sort sB.
Proof. now destruct sA, sB. Qed.
Lemma nested_binders_sort_relevance bs s :
 relevance_of_sort (nested_binders_sort bs s) = relevance_of_sort s.
Proof. induction bs; cbn; [reflexivity|now rw nested_product_relevance IHbs]. Qed.
Lemma nested_constructor_sort_relevance view s :
 relevance_of_sort (nested_constructor_sort s view) = relevance_of_sort s.
Proof. induction view; cbn; [reflexivity|now rw nested_product_relevance IHview]. Qed.

Section Checking.
Context {cf : checker_flags} {gc : GuardChecker}.

Lemma nested_sorts_local_ctx_app Σ Γ Δ Δ' us us' :
 sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
 sorts_local_ctx (lift_typing typing) Σ (Γ ,,, Δ) Δ' us' ->
 sorts_local_ctx (lift_typing typing) Σ Γ (Δ' ++ Δ) (us' ++ us).
Proof.
 intros left. induction Δ' as [|[na [b|] A s] tail IH] in us' |- *;
 destruct us' as [|u us']; cbn; try contradiction.
 - intros _. exact left.
 - intros [rest typed]. split; [exact (IH _ rest)|]. now rw app_context_assoc.
 - intros [rest typed]. split; [exact (IH _ rest)|]. now rw app_context_assoc.
 - intros [rest [typed eq]]. split; [now apply IH|]. split; [|exact eq].
   now rw app_context_assoc.
Qed.

Theorem nested_constructor_fields_typed Σ target u originals result s Γ view :
 nested_constructor_typed Σ target u originals result s Γ view ->
 sorts_local_ctx (lift_typing typing) Σ Γ
   (List.rev (nested_constructor_fields target u originals view))
   (nested_constructor_universes view).
Proof.
 induction 1; cbn; [exact tt|].
 apply nested_sorts_local_ctx_app; [|exact IHX].
 cbn. split; [exact tt|]. split; [assumption|constructor; reflexivity].
Qed.

Theorem nested_declaration_constructor_checked Σ source target md originals params result view ctor :
 md.(ind_params) = nested_binders_context params ->
 nested_binders_valid source target [] params ->
 nested_constructor_valid source target md originals (nested_binders_context params) ctor.2 ->
 nested_constructor_parameters target (abstract_ind_instance md) originals params ctor.2 ->
 nested_binders_typed (arities_env Σ target md) [] params ->
 nested_constructor_typed (arities_env Σ target md) target (abstract_ind_instance md)
   originals result view.(nbv_sort) (nested_binders_context params) ctor.2 ->
 isSortRel view.(nbv_sort) view.(nbv_relevance) ->
 ctx_inst (fun Γ t T => lift_typing typing (arities_env Σ target md) Γ (TermTyp t T))
   (nested_binders_context params ,,, List.rev (nested_constructor_fields target (abstract_ind_instance md) originals ctor.2))
   (skipn #|params| (nested_constructor_result ctor.2))
   (List.rev (lift_context #|nested_constructor_fields target (abstract_ind_instance md) originals ctor.2| 0
     (nested_body_indices view))) ->
 on_constructor (lift_typing typing) Σ target md result
   (nested_declaration_body target (abstract_ind_instance md) originals params result view)
   (nested_body_indices view)
   (nested_declaration_constructor target (abstract_ind_instance md) originals params result view.(nbv_sort) ctor)
   (nested_constructor_universes ctor.2).
Proof.
 intros parameters params_valid valid uniform params_typed fields_typed relevant indices.
 constructor.
 - apply nested_declaration_constructor_arity.
 - cbn [ind_sort]. now apply nested_declaration_constructor_shape.
 - split; [exact tt|].
   exists (nested_binders_sort params (nested_constructor_sort view.(nbv_sort) ctor.2)).
   split.
   + rw nested_binders_sort_correct (nested_constructor_sort_correct target (abstract_ind_instance md) originals).
     exact (nested_declaration_constructor_typed _ _ _ _ _ _ _ _ params_typed fields_typed).
   + constructor. split; [exact I|]. now rw nested_binders_sort_relevance nested_constructor_sort_relevance.
 - rw parameters. exact (nested_constructor_fields_typed _ _ _ _ _ _ _ _ fields_typed).
 - cbn [cstr_args cstr_indices]. rw parameters List.length_rev. exact indices.
 - exact I.
Qed.
Record nested_constructor_check Σ source target md originals params result view (ctor : ident * nested_constructor_view) := {
 ncc_valid : nested_constructor_valid source target md originals (nested_binders_context params) ctor.2;
 ncc_uniform : nested_constructor_parameters target (abstract_ind_instance md) originals params ctor.2;
 ncc_typed : nested_constructor_typed (arities_env Σ target md) target (abstract_ind_instance md)
   originals result view.(nbv_sort) (nested_binders_context params) ctor.2;
 ncc_indices : ctx_inst (fun Γ t T => lift_typing typing (arities_env Σ target md) Γ (TermTyp t T))
   (nested_binders_context params ,,, List.rev (nested_constructor_fields target (abstract_ind_instance md) originals ctor.2))
   (skipn #|params| (nested_constructor_result ctor.2))
   (List.rev (lift_context #|nested_constructor_fields target (abstract_ind_instance md) originals ctor.2| 0
     (nested_body_indices view)))
}.

Record nested_body_check Σ source target md originals params result view := {
 nbc_arity : typing Σ []
   (ind_type (nested_declaration_body target (abstract_ind_instance md) originals params result view))
   (tSort (ind_type_sort (nested_declaration_body target (abstract_ind_instance md) originals params result view)));
 nbc_constructors : All (nested_constructor_check Σ source target md originals params result view) view.(nbv_constructors);
 nbc_sorts : check_ind_sorts Σ (Some view.(nbv_elimination))
   (map (nested_declaration_constructor target (abstract_ind_instance md) originals params result view.(nbv_sort)) view.(nbv_constructors))
   (map (fun ctor => nested_constructor_universes ctor.2) view.(nbv_constructors))
   md.(ind_finite) view.(nbv_sort);
 nbc_relevance : isSortRel view.(nbv_sort) view.(nbv_relevance)
}.

Theorem nested_declaration_body_checked Σ source target md originals params result view :
 md.(ind_params) = nested_binders_context params ->
 nested_binders_valid source target [] params ->
 nested_binders_typed (arities_env Σ target md) [] params ->
 nested_body_check Σ source target md originals params result view ->
 on_ind_body (lift_typing typing) Σ target md result
   (nested_declaration_body target (abstract_ind_instance md) originals params result view).
Proof.
 intros parameters valid typed [arity constructors sorts relevance].
 refine {| ind_cunivs := map (fun ctor => nested_constructor_universes ctor.2) view.(nbv_constructors) |}.
 - rw parameters. apply nested_declaration_body_arity.
 - rw parameters. apply nested_declaration_body_sort.
 - split; [exact tt|]. exists (ind_type_sort (nested_declaration_body target (abstract_ind_instance md) originals params result view)).
   split; [exact arity|]. constructor. split; [exact I|].
   cbn [ind_type_sort]. rw !nested_binders_sort_relevance. apply relevance_super.
 - unfold on_constructors. cbn [nested_declaration_body ind_ctors ind_indices].
   clear sorts. induction constructors as [|ctor ctors [cv cu ct ci] rest IH]; cbn [map].
   + constructor.
   + constructor; [|exact IH].
     eapply nested_declaration_constructor_checked; eassumption.
 - exact tt.
 - exact sorts.
 - exact relevance.
Qed.

Lemma nested_binders_context_typed Σ Γ params :
 nested_binders_typed Σ Γ params -> wf_local Σ (nested_binders_context params ++ Γ).
Proof.
 induction 1; cbn [nested_binders_context map List.rev]; [assumption|].
 now rw -app_assoc.
Qed.

Theorem nested_declaration_block_checked Σ source target universes params originals copies :
 let md := nested_declaration_block target universes params originals copies in
 nested_binders_valid source target [] params ->
 nested_binders_typed Σ [] params ->
 nested_binders_typed (arities_env Σ target md) [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 on_inductive (lift_typing typing) Σ target md.
Proof.
 intros md valid typed staged bodies. constructor.
 - apply forall_nth_error_Alli. intros i body lookup.
   change (nth_error (mapi (nested_declaration_body target (abstract_ind_instance md) #|originals| params)
     (originals ++ copies)) i = Some body) in lookup.
   rw nth_error_mapi in lookup.
   destruct (nth_error (originals ++ copies) i) as [view|] eqn:found; [|discriminate].
   injection lookup as <-.
   eapply nested_declaration_body_checked; [reflexivity|exact valid|exact staged|].
   exact (Alli_nth_error _ _ _ _ _ _ bodies found).
 - change (wf_local Σ (nested_binders_context params)).
   rewrite <- (app_nil_r (nested_binders_context params)).
   exact (nested_binders_context_typed _ _ _ typed).
 - apply nested_declaration_block_parameters.
 - reflexivity.
 - reflexivity.
 - right. change (Alli (fun i body => All (fun cd =>
     comparison_positive_constructor (convSpec0 typing) Σ target md i [] cd.(cstr_type))
     body.(ind_ctors)) 0 md.(ind_bodies)).
   apply forall_nth_error_Alli. intros i body lookup.
   change (nth_error (mapi (nested_declaration_body target (abstract_ind_instance md) #|originals| params)
     (originals ++ copies)) i = Some body) in lookup.
   rw nth_error_mapi in lookup.
   destruct (nth_error (originals ++ copies) i) as [view|] eqn:found; [|discriminate].
   injection lookup as <-.
   pose proof (nbc_constructors _ _ _ _ _ _ _ _ (Alli_nth_error _ _ _ _ _ _ bodies found))
     as constructors.
   change (All (fun cd => comparison_positive_constructor (convSpec0 typing) Σ target md i [] cd.(cstr_type))
     (map (nested_declaration_constructor target (abstract_ind_instance md) #|originals| params i view.(nbv_sort))
       view.(nbv_constructors))).
   induction constructors as [|ctor ctors checked tail ih]; cbn [map]; constructor.
   + apply (nested_declaration_constructor_production source); [exact valid|].
     exact (ncc_valid _ _ _ _ _ _ _ _ _ checked).
   + exact ih.
Qed.

(** Installing a checked specialization preserves global well-formedness. *)
Theorem nested_declaration_environment_checked univs retro rest source target universes params originals copies :
 let base := mk_global_env univs rest retro in
 let Σ := (base, universes) in
 let md := nested_declaration_block target universes params originals copies in
 wf base -> fresh_global target rest -> on_udecl univs universes ->
 nested_binders_valid source target [] params ->
 nested_binders_typed Σ [] params ->
 nested_binders_typed (arities_env Σ target md) [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 wf (mk_global_env univs ((target, InductiveDecl md) :: rest) retro).
Proof.
 intros base Σ md [univs_wf decls_wf] fresh universes_wf valid typed staged bodies.
 split; [exact univs_wf|]. constructor; [exact decls_wf|].
 constructor; [exact fresh|exact universes_wf|].
 exact (nested_declaration_block_checked Σ source target universes params originals copies valid typed staged bodies).
Qed.
End Checking.
