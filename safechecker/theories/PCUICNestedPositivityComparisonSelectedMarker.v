(* Distributed under the terms of the MIT license. *)
(** Derived nesting introduction rule: one admissible selected marker is
    sufficient. The universal fresh-marker obligation follows by permutation,
    checked-declaration source typing, and annotation transport. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICClosed PCUICCaseInstantiation.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityComparisonMarkerChoice PCUICNestedPositivitySourceTyping
 PCUICNestedPositivityFreshness TemplateNestedPositivityInstantiation TemplateNestedPositivityAbstractionReflection.
From Stdlib Require Import Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section SelectedMarker.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (cmp:global_env_ext->context->conv_pb->term->term->term->Type) (kn:kername) (md:mutual_inductive_body).
Theorem comparison_positive_argument_one_marker heads Γ ind u args container body nrec selected :
 declared_inductive Σ ind container body ->
 container.(ind_bodies) = [body] ->
 nested_indices_nonrecursive kn u container.(ind_params) (firstn container.(ind_npars) args) body ->
 ind.(inductive_ind) = 0 -> ind.(inductive_mind) <> kn ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 nrec <= container.(ind_npars) -> #|args| = ind_realargs body ->
 All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) (skipn nrec args) -> closedn #|Γ| (tInd ind u args) ->
 nested_capture_free Σ Γ (tInd ind u args) ->
 lookup_env Σ selected = None -> selected <> kn ->
 All (fun h:nesting_head => Box (selected <> h.1.(inductive_mind))) heads ->
 All (fun occurrence_term => Box (no_ind_occ selected occurrence_term)) args ->
 All (fun cd => ∑ abstracted,
   comparison_abstract_nested_constructor cmp (Σ.1,container.(ind_universes)) ind (mkInd selected 0) (abstract_ind_instance container) nrec
     (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params))
     (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
   comparison_positive_container cmp Σ kn md ((mkInd selected 0,u)::heads) Γ (mkInd selected 0) u
     (nested_constructor_instance u (firstn container.(ind_npars) args) abstracted)) body.(ind_ctors) ->
 comparison_positive_argument cmp Σ kn md heads Γ (tInd ind u args).
Proof.
 intros declared bodies independent index foreign npars prefix arity absent closed captures missing current active actuals fields.
 eapply cpa_nested with (container:=container) (body:=body) (nrec:=nrec); try eassumption.
 intros marker marker_missing marker_current marker_zero marker_heads marker_args marker_sources.
 destruct marker as [target target_index]; cbn in marker_zero. subst target_index.
 change (lookup_env Σ target = None) in marker_missing.
 assert (owner_selected : ind.(inductive_mind) <> selected).
 { destruct (declared_inductive_to_gen (wfΣ:=wfΣ) declared) as [found at_body].
   unfold declared_minductive_gen in found. intro equal. rewrite equal, missing in found. discriminate. }
 assert (owner_target : ind.(inductive_mind) <> target).
 { destruct (declared_inductive_to_gen (wfΣ:=wfΣ) declared) as [found at_body].
   unfold declared_minductive_gen in found. intro equal. rewrite equal, marker_missing in found. discriminate. }
 assert (formal : firstn nrec (to_extended_list (smash_context [] container.(ind_params))) =
     map tRel (firstn nrec (List.rev (seq 0 container.(ind_npars))))).
 { apply nested_constructor_formal_parameters. symmetry; exact npars. }
 assert (length_actual : #|firstn container.(ind_npars) args| = #|smash_context [] container.(ind_params)|).
 { rewrite length_firstn, smash_context_length, <- npars.
   pose proof (nested_declared_inductive_arity (wfΣ:=wfΣ) ind.(inductive_mind) ind.(inductive_ind) container body declared) as dimensions.
   apply Nat.min_l. rewrite arity, dimensions, <- npars. cbn. lia. }
 assert (declared_zero : declared_inductive Σ (mkInd ind.(inductive_mind) 0) container body).
 { destruct ind as [owner idx]; cbn in index; subst idx; exact declared. }
 pose proof (nested_declared_body_sources_typed (wfΣ:=wfΣ) ind.(inductive_mind) container body declared_zero) as sources.
 revert fields marker_sources sources. generalize body.(ind_ctors) as constructors.
 intro constructors. induction constructors as [|cd constructors ih]; intros fields marker_sources sources; [constructor|].
 destruct (nested_all_uncons fields) as [[abstracted [abstracts positive]] remaining].
 destruct (nested_all_uncons marker_sources) as [[target_source] target_remaining].
 destruct (nested_all_uncons sources) as [[T typed] source_remaining].
 constructor; [|exact (ih remaining target_remaining source_remaining)].
 rewrite formal in abstracts |- *.
 eapply comparison_fresh_constructor_field_choice with (left:=selected) (abstracted:=abstracted); try eassumption.
 - eapply (typing_undeclared_inductive_absent (Σ:=(Σ.1,container.(ind_universes)))); eassumption.
 - now apply All_firstn.
 - now apply All_firstn.
 - rewrite length_actual. exact (subject_closed (Σ:=(Σ.1,container.(ind_universes))) (wfΣ:=wfΣ) typed).
 - change (is_true (forallb (closedn #|Γ|) args)) in closed.
   apply All_forallb, All_firstn, forallb_All; exact closed.
Qed.
End SelectedMarker.
