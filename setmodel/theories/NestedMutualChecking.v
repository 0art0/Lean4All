(* Distributed under the terms of the MIT license. *)
(** Full declaration checking for assembled specialization views. The inputs
    are local typing, index, universe and relevance certificates. In particular
    no [on_constructor] or [on_inductive] certificate for the output is assumed.
    Producing these inputs from an arbitrary nested source remains separate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations NestedMutualTyping.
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
