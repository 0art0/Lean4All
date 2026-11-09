(* Distributed under the terms of the MIT license. *)
(** Recover an opening's origin before visiting its descendants. This makes its
    capture plan available when constructing lexical bindings for those children. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICClosedTyp
 PCUICGuardSpecification PCUICCaseInstantiation.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax TemplateNestedPositivityReflection.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedExpansionNumbering
 NestedGenericPositivity NestedGenericExpansion NestedGenericCopyCaptures NestedCaptureSourceScope.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Section Opening.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).
Definition generic_opening_origin Γ heads ind u args container body nrec marker children
 bindings next start numbered
 (assumptions : All (fun d => d.(decl_body) = None) Γ)
 (context_scope : closedn_ctx 0 Γ)
 (arguments_scope : forallb (closedn #|Γ|) args)
 (declared : declared_inductive Σ ind container body)
 (single : container.(ind_bodies) = [body])
 (independent : nested_indices_nonrecursive owner u container.(ind_params)
   (firstn container.(ind_npars) args) body)
 (zero : ind.(inductive_ind) = 0)
 (parameters : container.(ind_npars) = context_assumptions container.(ind_params))
 (prefix : nrec <= container.(ind_npars))
 (count : #|args| = ind_realargs body)
 (children_ok : All2 (fun cd child => ∑ abstracted,
   abstract_nested_constructor Σ ind marker (abstract_ind_instance container) nrec
     (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params))
     (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
   generic_container_expansion Σ owner md ((marker,u)::heads) Γ marker u
     (nested_generic_constructor_instance u nrec args container body abstracted) child)%type
   body.(ind_ctors) children)
 (numbered_ok : nested_constructors_numbering (((marker,u),next)::bindings) start children numbered) :
 generic_copy_origin Σ owner md
   {| nncopy_ind := ind; nncopy_instance := u; nncopy_arguments := args;
      nncopy_marker := marker; nncopy_constructors := numbered |}.
Proof.
 assert (enough : container.(ind_npars) <= #|args|).
 { rw count (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ declared) -parameters. cbn. lia. }
 assert (params_scope : closedn_ctx 0 (smash_context [] container.(ind_params))).
 { apply closedn_ctx_spec. apply (closed_smash_context_unfold 0 _).
   apply closedn_ctx_spec. exact (declared_inductive_closed_params (wfΣ := wfΣ) declared). }
 refine (@Build_generic_copy_origin Σ owner md
   {| nncopy_ind := ind; nncopy_instance := u; nncopy_arguments := args; nncopy_marker := marker; nncopy_constructors := numbered |} Γ heads assumptions context_scope arguments_scope
   container body nrec declared single parameters prefix enough count params_scope independent _).
 pose proof (nested_copy_sources_scoped Σ wfΣ _ _ _ _ declared zero parameters count) as sources_scope.
 rw length_firstn (Nat.min_l _ _ enough) in sources_scope.
 cbn [nncopy_ind nncopy_instance nncopy_arguments nncopy_marker nncopy_constructors].
 revert numbered start numbered_ok sources_scope.
 induction children_ok as [|cd child cds cs [abstracted [abstraction expanded]] tail IH];
   intros numbered start numbering scopes; inversion numbering; subst.
 - constructor.
 - inversion scopes as [|? ? scoped scopes_tail]; subst. constructor.
   + exists abstracted. split.
     * split; [eapply nested_constructor_abstraction_closed; eassumption|exact abstraction].
     * rw ((proj1 (proj2 nested_numbering_erases)) _ _ _ _ ltac:(eassumption)). exact expanded.
   + eapply IH; eassumption.
Defined.
End Opening.
