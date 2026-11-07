(* Distributed under the terms of the MIT license. *)

(** * PCUICNestedPositivityMarkerChoice *)

(** A constructor-field certificate built with one fresh marker can be reused
    with any other admissible marker. Neither marker needs a typing declaration. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICClosed.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySpec PCUICNestedPositivityTransport
  TemplateNestedPositivityReflection.
From MetaRocq.PCUIC Require PCUICCaseInstantiation PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping PCUICCumulativitySpec PCUICEquality PCUICWfUniverses PCUICUnivSubst PCUICSigmaCalculus PCUICContextSubst PCUICCtxInst PCUICSubstitution PCUICPositivityReduction PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICCases.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From Stdlib Require Lia ssreflect ssrbool.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound PCUICNormalCertificate PCUICNormalComplete.
From Equations Require Equations.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section MarkerChoice.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (kn : kername) (md : mutual_inductive_body)
 (left right : kername)
 (left_missing : lookup_env Σ left = None) (right_missing : lookup_env Σ right = None)
 (left_current : left <> kn) (right_current : right <> kn).
Let f := nested_swap_name left right.
Let map_head (h:nesting_head) : nesting_head := (nested_map_inductive f h.1,h.2).
Lemma nested_choice_current_fixed : f kn = kn.
Proof. apply nested_swap_name_fixed; congruence. Qed.
Lemma nested_choice_heads_fixed heads :
 All (fun h:nesting_head => Box (left <> h.1.(inductive_mind))) heads ->
 All (fun h:nesting_head => Box (right <> h.1.(inductive_mind))) heads ->
 map map_head heads = heads.
Proof.
 intros hl hr. induction hl as [|[ind u] heads [first] rest ih]; [reflexivity|].
 destruct (nested_all_uncons hr) as [[next] tail]. cbn in *.
 change (map_head (ind,u)::map map_head heads = (ind,u)::heads).
 rewrite (ih tail). unfold map_head, nested_map_inductive; cbn.
 destruct ind as [name idx]; cbn in *. f_equal. f_equal. f_equal.
 apply nested_swap_name_fixed; congruence.
Qed.
Lemma nested_choice_arguments_fixed args :
 All (fun occurrence_term => Box (no_ind_occ left occurrence_term)) args -> All (fun occurrence_term => Box (no_ind_occ right occurrence_term)) args ->
 map annotation_skeleton (map (nested_map_names f) args) = map annotation_skeleton args.
Proof.
 intros hl hr. induction hl as [|a args [first] rest ih]; [reflexivity|].
 destruct (nested_all_uncons hr) as [[next] tail]. cbn. rewrite (ih tail).
 f_equal. exact (nested_swap_fresh_skeleton left right a first next).
Qed.

Theorem nested_fresh_constructor_field_choice
 heads Γ owner original_u nrec variables source_context source u actual abstracted :
 owner.(inductive_mind) <> left -> owner.(inductive_mind) <> right ->
 All (fun h:nesting_head => Box (left <> h.1.(inductive_mind))) heads ->
 All (fun h:nesting_head => Box (right <> h.1.(inductive_mind))) heads ->
 no_ind_occ left source -> no_ind_occ right source ->
 All (fun occurrence_term => Box (no_ind_occ left occurrence_term)) actual -> All (fun occurrence_term => Box (no_ind_occ right occurrence_term)) actual ->
 closedn #|actual| source -> forallb (closedn #|Γ|) actual ->
 abstract_nested_constructor Σ owner (mkInd left 0) original_u nrec
   (map tRel variables) source_context source abstracted ->
 nested_positive_container Σ kn md ((mkInd left 0,u)::heads) Γ (mkInd left 0) u
   (nested_constructor_instance u actual abstracted) ->
 ∑ result, abstract_nested_constructor Σ owner (mkInd right 0) original_u nrec
   (map tRel variables) source_context source result *
 nested_positive_container Σ kn md ((mkInd right 0,u)::heads) Γ (mkInd right 0) u
   (nested_constructor_instance u actual result).
Proof.
 intros owner_left owner_right heads_left heads_right source_left source_right actual_left actual_right
   source_closed actual_closed abstracts positive.
 assert (owner_fixed : f owner.(inductive_mind) = owner.(inductive_mind)).
 { apply nested_swap_name_fixed; assumption. }
 assert (marker : nested_map_inductive f (mkInd left 0) = mkInd right 0).
 { unfold nested_map_inductive; cbn. f_equal. apply nested_swap_name_left. }
 destruct (nested_fresh_swap_abstraction wfΣ left right left_missing right_missing owner (mkInd left 0)
   original_u nrec owner_fixed _ _ _ _ abstracts variables eq_refl source_context)
   as [renamed [abstract_renamed same_renamed]].
 change (abstract_nested_constructor Σ owner (nested_map_inductive f (mkInd left 0)) original_u nrec
   (map tRel variables) source_context (nested_map_names f source) renamed) in abstract_renamed.
 rewrite marker in abstract_renamed.
 destruct (nested_constructor_abstraction_annotations owner (mkInd right 0) original_u nrec
   _ _ _ _ abstract_renamed variables eq_refl source_context source
   (nested_swap_fresh_skeleton left right source source_left source_right)) as [final [abstract_final same_final]].
 exists final; split; [exact abstract_final|].
 assert (instance_closed : closedn #|Γ| (nested_constructor_instance u actual abstracted)).
 { eapply nested_constructor_instance_closed; eassumption. }
 pose proof (nested_positive_container_swap wfΣ left right left_missing right_missing kn md nested_choice_current_fixed
   _ _ _ _ _ positive instance_closed Γ eq_refl eq_refl) as swapped.
 change (nested_positive_container Σ kn md
    ((nested_map_inductive f (mkInd left 0),u)::map map_head heads) Γ (nested_map_inductive f (mkInd left 0)) u
    (nested_map_names f (nested_constructor_instance u actual abstracted))) in swapped.
 rewrite marker, (nested_choice_heads_fixed heads heads_left heads_right) in swapped.
 eapply nested_positive_container_annotation_transport; [exact swapped| | |reflexivity].
 - unfold nested_constructor_instance. rewrite nested_map_names_subst, nested_map_names_instance, map_rev.
   apply same_annotations_subst.
   + rewrite !map_rev. exact (f_equal (@List.rev term) (nested_choice_arguments_fixed actual actual_left actual_right)).
   + apply nested_same_annotations_instance. exact (eq_trans same_renamed same_final).
 - eapply nested_constructor_instance_closed; eassumption.
Qed.
End MarkerChoice.

(** * PCUICNestedPositivitySelectedMarker *)

(** Derived nesting introduction rule: one admissible selected marker is
    sufficient. The universal fresh-marker obligation follows by permutation,
    checked-declaration source typing, and annotation transport. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICClosed PCUICCaseInstantiation.
Import PCUICClosedTyp.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Import Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section SelectedMarker.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (kn:kername) (md:mutual_inductive_body).
Theorem nested_positive_argument_one_marker heads Γ ind u args container body nrec selected :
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
   abstract_nested_constructor Σ ind (mkInd selected 0) (abstract_ind_instance container) nrec
     (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params))
     (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
   nested_positive_container Σ kn md ((mkInd selected 0,u)::heads) (Γ ,,, nested_open_context u container nrec args) (mkInd selected 0) u
     (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted)) body.(ind_ctors) ->
 nested_positive_argument Σ kn md heads Γ (tInd ind u args).
Proof.
 intros declared bodies independent index foreign npars prefix arity absent closed captures missing current active actuals fields.
 eapply npa_nested with (container:=container) (body:=body) (nrec:=nrec); try eassumption.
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
 assert (open_length : #|nested_open_arguments container nrec args| = #|smash_context [] container.(ind_params)|).
 { rewrite nested_open_arguments_length, smash_context_length, <- npars; [reflexivity|exact prefix|].
   revert length_actual. rewrite length_firstn, smash_context_length, <- npars. lia. }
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
 eapply nested_fresh_constructor_field_choice with (left:=selected) (abstracted:=abstracted); try eassumption.
 - eapply (typing_undeclared_inductive_absent (Σ:=(Σ.1,container.(ind_universes)))); eassumption.
 - now apply nested_open_arguments_no_ind_occ.
 - now apply nested_open_arguments_no_ind_occ.
 - rewrite open_length. exact (subject_closed (Σ:=(Σ.1,container.(ind_universes))) (wfΣ:=wfΣ) typed).
 - change (is_true (forallb (closedn #|Γ|) args)) in closed.
   rewrite app_context_length, (nested_open_context_length u container nrec args npars).
   apply nested_open_arguments_closed. exact closed.
Qed.
End SelectedMarker.

(** * PCUICNestedPositivityComparisonMarkerChoice *)

(** A constructor-field certificate built with one fresh marker can be reused
    with any other admissible marker. Neither marker needs a typing declaration. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICClosed.
Import PCUICNestedPositivitySpec PCUICNestedPositivityTransport TemplateNestedPositivityReflection.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section MarkerChoice.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (cmp:global_env_ext->context->conv_pb->term->term->term->Type) (kn : kername) (md : mutual_inductive_body)
 (left right : kername)
 (left_missing : lookup_env Σ left = None) (right_missing : lookup_env Σ right = None)
 (left_current : left <> kn) (right_current : right <> kn).
Let f := nested_swap_name left right.
Let map_head (h:nesting_head) : nesting_head := (nested_map_inductive f h.1,h.2).
Lemma comparison_choice_current_fixed : f kn = kn.
Proof. apply nested_swap_name_fixed; congruence. Qed.
Lemma comparison_choice_heads_fixed heads :
 All (fun h:nesting_head => Box (left <> h.1.(inductive_mind))) heads ->
 All (fun h:nesting_head => Box (right <> h.1.(inductive_mind))) heads ->
 map map_head heads = heads.
Proof.
 intros hl hr. induction hl as [|[ind u] heads [first] rest ih]; [reflexivity|].
 destruct (nested_all_uncons hr) as [[next] tail]. cbn in *.
 change (map_head (ind,u)::map map_head heads = (ind,u)::heads).
 rewrite (ih tail). unfold map_head, nested_map_inductive; cbn.
 destruct ind as [name idx]; cbn in *. f_equal. f_equal. f_equal.
 apply nested_swap_name_fixed; congruence.
Qed.
Lemma comparison_choice_arguments_fixed args :
 All (fun occurrence_term => Box (no_ind_occ left occurrence_term)) args -> All (fun occurrence_term => Box (no_ind_occ right occurrence_term)) args ->
 map annotation_skeleton (map (nested_map_names f) args) = map annotation_skeleton args.
Proof.
 intros hl hr. induction hl as [|a args [first] rest ih]; [reflexivity|].
 destruct (nested_all_uncons hr) as [[next] tail]. cbn. rewrite (ih tail).
 f_equal. exact (nested_swap_fresh_skeleton left right a first next).
Qed.

Theorem comparison_fresh_constructor_field_choice
 heads Γ owner source_universes original_u nrec variables source_context source u actual abstracted :
 owner.(inductive_mind) <> left -> owner.(inductive_mind) <> right ->
 All (fun h:nesting_head => Box (left <> h.1.(inductive_mind))) heads ->
 All (fun h:nesting_head => Box (right <> h.1.(inductive_mind))) heads ->
 no_ind_occ left source -> no_ind_occ right source ->
 All (fun occurrence_term => Box (no_ind_occ left occurrence_term)) actual -> All (fun occurrence_term => Box (no_ind_occ right occurrence_term)) actual ->
 closedn #|actual| source -> forallb (closedn #|Γ|) actual ->
 comparison_abstract_nested_constructor cmp (Σ.1,source_universes) owner (mkInd left 0) original_u nrec
   (map tRel variables) source_context source abstracted ->
 comparison_positive_container cmp Σ kn md ((mkInd left 0,u)::heads) Γ (mkInd left 0) u
   (nested_constructor_instance u actual abstracted) ->
 ∑ result, comparison_abstract_nested_constructor cmp (Σ.1,source_universes) owner (mkInd right 0) original_u nrec
   (map tRel variables) source_context source result *
 comparison_positive_container cmp Σ kn md ((mkInd right 0,u)::heads) Γ (mkInd right 0) u
   (nested_constructor_instance u actual result).
Proof.
 intros owner_left owner_right heads_left heads_right source_left source_right actual_left actual_right
   source_closed actual_closed abstracts positive.
 assert (owner_fixed : f owner.(inductive_mind) = owner.(inductive_mind)).
 { apply nested_swap_name_fixed; assumption. }
 assert (marker : nested_map_inductive f (mkInd left 0) = mkInd right 0).
 { unfold nested_map_inductive; cbn. f_equal. apply nested_swap_name_left. }
 destruct(comparison_abstraction_swap (Σ:=(Σ.1,source_universes))
   wfΣ left right left_missing right_missing cmp owner (mkInd left 0) original_u nrec
   _ _ _ _ abstracts source_left source_right)as [final [abstract_final same_final]].
 change (comparison_abstract_nested_constructor cmp (Σ.1,source_universes) owner
   (nested_map_inductive f (mkInd left 0)) original_u nrec (map tRel variables) source_context source final)
   in abstract_final.
 rewrite marker in abstract_final.
 exists final; split; [exact abstract_final|].
 assert (instance_closed : closedn #|Γ| (nested_constructor_instance u actual abstracted)).
 { eapply nested_comparison_constructor_instance_closed; eassumption. }
 pose proof (comparison_positive_container_swap wfΣ left right left_missing right_missing cmp kn md comparison_choice_current_fixed
   _ _ _ _ _ positive instance_closed Γ eq_refl eq_refl) as swapped.
 change (comparison_positive_container cmp Σ kn md
    ((nested_map_inductive f (mkInd left 0),u)::map map_head heads) Γ (nested_map_inductive f (mkInd left 0)) u
    (nested_map_names f (nested_constructor_instance u actual abstracted))) in swapped.
 rewrite marker, (comparison_choice_heads_fixed heads heads_left heads_right) in swapped.
 eapply comparison_positive_container_annotation_transport; [exact swapped| | |reflexivity].
 - unfold nested_constructor_instance. rewrite nested_map_names_subst, nested_map_names_instance, map_rev.
   apply same_annotations_subst.
   + rewrite !map_rev. exact (f_equal (@List.rev term) (comparison_choice_arguments_fixed actual actual_left actual_right)).
   + apply nested_same_annotations_instance. exact same_final.
 - eapply nested_comparison_constructor_instance_closed; eassumption.
Qed.
End MarkerChoice.

(** * PCUICNestedPositivityComparisonSelectedMarker *)

(** Derived nesting introduction rule: one admissible selected marker is
    sufficient. The universal fresh-marker obligation follows by permutation,
    checked-declaration source typing, and annotation transport. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICClosed PCUICCaseInstantiation.
Import PCUICClosedTyp.
Import PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Import Lia.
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
   comparison_positive_container cmp Σ kn md ((mkInd selected 0,u)::heads) (Γ ,,, nested_open_context u container nrec args) (mkInd selected 0) u
     (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted)) body.(ind_ctors) ->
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
 assert (open_length : #|nested_open_arguments container nrec args| = #|smash_context [] container.(ind_params)|).
 { rewrite nested_open_arguments_length, smash_context_length, <- npars; [reflexivity|exact prefix|].
   revert length_actual. rewrite length_firstn, smash_context_length, <- npars. lia. }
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
 - now apply nested_open_arguments_no_ind_occ.
 - now apply nested_open_arguments_no_ind_occ.
 - rewrite open_length. exact (subject_closed (Σ:=(Σ.1,container.(ind_universes))) (wfΣ:=wfΣ) typed).
 - change (is_true (forallb (closedn #|Γ|) args)) in closed.
   rewrite app_context_length, (nested_open_context_length u container nrec args npars).
   apply nested_open_arguments_closed. exact closed.
Qed.
End SelectedMarker.

(** * PCUICNestedPositivityMarkerRestoration *)

(** Restore a fresh symbolic inductive to its original owner and uniform prefix.
    Binder traversal lifts that prefix and retains annotation caches, matching
    constructor abstraction. For every typed source abstraction, restoration is
    typed at the original type and convertible to the source. Original uniformity
    witnesses justify prefix replacement even when their reductions are nontrivial.
    The symbolic output itself is never assigned a typing judgment. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICClosedTyp PCUICGuardSpecification PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping PCUICCumulativitySpec PCUICEquality PCUICWfUniverses.
Import PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound.
Import PCUICNestedPositivityTransport PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Import Equations.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Fixpoint nested_restore_marker (marker owner:inductive)(parameters:list term)(t:term):term:=
 match t with
 | tRel _ | tVar _ | tSort _ | tConst _ _ => t
 | tEvar ev args => tEvar ev(map(nested_restore_marker marker owner parameters)args)
 | tProd na sa sb A B => tProd na sa sb
     (nested_restore_marker marker owner parameters A)
     (nested_restore_marker marker owner (map(lift 1 0)parameters)B)
 | tLambda na sa sb A B b => tLambda na sa sb
     (nested_restore_marker marker owner parameters A) B
     (nested_restore_marker marker owner (map(lift 1 0)parameters)b)
 | tLetIn na s b A t B => tLetIn na s
     (nested_restore_marker marker owner parameters b)
     (nested_restore_marker marker owner parameters A)
     (nested_restore_marker marker owner (map(lift 1 0)parameters)t) B
 | tApp na sa sb A B f a => tApp na sa sb A B
     (nested_restore_marker marker owner parameters f)(nested_restore_marker marker owner parameters a)
 | tInd ind u args =>
     let restored:=map(nested_restore_marker marker owner parameters)args in
     if eqb ind marker then tInd owner u(parameters++restored) else tInd ind u restored
 | tConstruct ind c u args => tConstruct ind c u(map(nested_restore_marker marker owner parameters)args)
 | tCase ci p c branches => tCase ci
     {|puinst:=p.(puinst);psort:=p.(psort);
       pparams:=map(nested_restore_marker marker owner parameters)p.(pparams);
       pindices:=map(nested_restore_marker marker owner parameters)p.(pindices);pcontext:=p.(pcontext);
       preturn:=nested_restore_marker marker owner(map(lift #|p.(pcontext)| 0)parameters)p.(preturn)|}
     (nested_restore_marker marker owner parameters c)
     (map(fun b=>{|bcontext:=b.(bcontext);
       bbody:=nested_restore_marker marker owner(map(lift #|b.(bcontext)| 0)parameters)b.(bbody)|})branches)
 | tProj p u args s c => tProj p u args s(nested_restore_marker marker owner parameters c)
 | tFix defs i => tFix(map(map_def(nested_restore_marker marker owner parameters)
       (nested_restore_marker marker owner(map(lift #|defs| 0)parameters)))defs)i
 | tCoFix defs i => tCoFix(map(map_def(nested_restore_marker marker owner parameters)
       (nested_restore_marker marker owner(map(lift #|defs| 0)parameters)))defs)i
 | tPrim p => tPrim(map_prim(nested_restore_marker marker owner parameters)p)
 end.

Lemma nested_restore_marker_absent marker owner t :
 forall parameters,no_ind_occ marker.(inductive_mind)t -> nested_restore_marker marker owner parameters t=t.
Proof.
 induction t using term_forall_list_ind;intros parameters absent;cbn in *;
 unfold test_def,map_def in *;cbn in *;repeat rtoProp;
 try solve[solve_all;repeat progress(f_equal;solve_all)].
 - destruct(eqb_spec i marker)as[same|different].
   + subst i. rw eqb_refl in H. discriminate.
   + f_equal. solve_all.
 - unfold test_predicate_k,test_branch_k in *. cbn in *. repeat rtoProp.
   destruct p. cbn in *. solve_all;repeat progress(f_equal;solve_all).
Qed.

Section Typed.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ).
Lemma nested_inductive_arguments_conversion Γ ind u args args' T
 (typed:typing Σ Γ (tInd ind u args)T)
 (related:All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)args args'):
 cumulSpec0 typing Σ Γ Conv(tInd ind u args)(tInd ind u args')T.
Proof.
 depind typed.
 - eapply cumul_Ind;try eassumption.
   + apply cmp_universe_instance_refl. intro level;reflexivity.
   + match goal with inputs:ctx_inst _ _ _ _ |- _ =>
       pose proof(cumul_ctx_inst_of_conv_pairs wfΣ _ _ _ _ inputs related)as compared end.
     eapply cumul_ctx_inst_impl;[exact compared|]. intros ? ? ? evidence;exact evidence.1.
 - eapply conversion_retype;[exact wfΣ| |eapply type_Cumul;eassumption].
   eapply IHtyped1;try reflexivity;eassumption.
Qed.

Lemma nested_uniform_arguments_conversion Γ nrec args parameters
 (uniform:All2(positivity_reduction Σ Γ)(firstn nrec args)parameters):
 All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)
   args (parameters++skipn nrec args).
Proof.
 assert(tail:All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)
   (skipn nrec args)(skipn nrec args)).
 { apply All2_refl. intros a A typed. now apply cumul_Refl. }
 pose proof(All2_app _ _ _ _ _ _ _
   (All2_impl uniform (fun a b reduced=>nested_head_reduction_comparison wfΣ hInj hHeads Γ a b reduced))
   tail) as compared.
 now rw firstn_skipn in compared.
Qed.

Theorem nested_abstraction_restoration owner marker u nrec
 (fresh:lookup_env Σ marker.(inductive_mind)=None):
 forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall T,typing Σ Γ source T -> no_ind_occ marker.(inductive_mind)source ->
 cumulSpec0 typing Σ Γ Conv source(nested_restore_marker marker owner parameters output)T.
Proof.
 fix restore 5. intros parameters Γ source output abstraction T typed missing.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sa sb A B A' B' domain body
 |parameters Γ na sa sb A B b A' b' domain body
 |parameters Γ t next output reduction rest].
 - rw (nested_restore_marker_absent marker owner t parameters missing). now apply cumul_Refl.
 - cbn[nested_restore_marker]. rw eqb_refl.
   assert(arguments:All(no_ind_occ marker.(inductive_mind))args).
   { cbn in missing. apply andb_and in missing as [_ free]. now apply forallb_All. }
   assert(unchanged:map(nested_restore_marker marker owner parameters)(skipn nrec args)=skipn nrec args).
   { transitivity(map(fun x:term=>x)(skipn nrec args));[|apply map_id].
     apply map_ext_in. intros arg member.
     destruct(All_In _ _ _ member (All_skipn (n:=nrec) arguments))as[free].
     now apply nested_restore_marker_absent. }
   rw unchanged. eapply nested_inductive_arguments_conversion;[exact typed|].
   now apply nested_uniform_arguments_conversion.
 - cbn[nested_restore_marker].
   assert(different:ind<>marker).
   { intro same;subst ind. cbn in missing. rw eqb_refl in missing. discriminate. }
   destruct(eqb_specT ind marker);[contradiction|].
   eapply nested_inductive_arguments_conversion;[exact typed|].
   cbn in missing. apply andb_and in missing as [_ free]. apply forallb_All in free.
   clear typed foreign different n. revert free.
   induction fields as[|arg out args outputs child children ih];intro free;cbn;[constructor|].
   destruct(nested_all_uncons free)as[head tail]. constructor.
   + intros A typed. exact(restore _ _ _ _ child _ typed head).
   + now apply ih.
 - cbn in missing. apply andb_and in missing as[freeA freeB]. cbn[nested_restore_marker].
   pose proof(annotated_prod_decl typed)as dom_typed.
   pose proof(inversion_Prod_codom typed)as body_typed.
   pose proof(restore _ _ _ _ domain _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body _ body_typed freeB)as cB.
   assert(compared:cumulSpec0 typing Σ Γ Conv(tProd na sa sb A B)
     (tProd na sa sb(nested_restore_marker marker owner parameters A')
       (nested_restore_marker marker owner(map(lift 1 0)parameters)B'))
     (tSort(Sort.sort_of_product sa sb))).
   { eapply cumul_Prod;[reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact dom_typed|exact cA|exact cB].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ body_typed). }
   exact(conversion_retype wfΣ compared typed).
 - cbn in missing. apply andb_and in missing as[freeA freeb]. cbn[nested_restore_marker].
   destruct(ComputationalSoundness.annotated_lambda_parts typed)as[dom_typed[cod_typed body_typed]].
   pose proof(restore _ _ _ _ domain _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body _ body_typed freeb)as cb.
   assert(compared:cumulSpec0 typing Σ Γ Conv(tLambda na sa sb A B b)
     (tLambda na sa sb(nested_restore_marker marker owner parameters A')B
       (nested_restore_marker marker owner(map(lift 1 0)parameters)b'))(tProd na sa sb A B)).
   { eapply cumul_Lambda;[reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact dom_typed|exact cA| |exact cb].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ cod_typed).
     - now apply cumul_Refl. }
   exact(conversion_retype wfΣ compared typed).
 - pose proof(positivity_reduction_typing wfΣ hInj hHeads _ _ _ reduction _ typed)as next_typed.
   pose proof(nested_no_ind_occ_reduction wfΣ marker.(inductive_mind) fresh _ _ _ reduction missing)as next_missing.
   pose proof(restore _ _ _ _ rest _ next_typed next_missing)as compared.
   eapply cumul_Trans;[exact(typing_closed_context typed)| |exact compared].
   exact(nested_head_reduction_comparison wfΣ hInj hHeads _ _ _ reduction _ typed).
Qed.

Corollary nested_fresh_abstraction_restoration owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (typed:typing Σ Γ source T):
 cumulSpec0 typing Σ Γ Conv source(nested_restore_marker marker owner parameters output)T.
Proof.
 eapply nested_abstraction_restoration;[exact fresh|exact abstraction|exact typed|].
 eapply typing_undeclared_inductive_absent;eassumption.
Qed.
Corollary nested_fresh_abstraction_restoration_typing owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (typed:typing Σ Γ source T):
 typing Σ Γ(nested_restore_marker marker owner parameters output)T.
Proof.
 eapply cumul_typing;[exact wfΣ|].
 eapply nested_fresh_abstraction_restoration;eassumption.
Qed.
End Typed.

(** * PCUICNestedPositivityTypedAbstraction *)

(** Annotated specification for typed constructor abstraction. Uniformity is
    typed conversion, including SProp proof irrelevance. Only nonproof sources
    may traverse children or take selected reductions. Restoration preserves
    typing and conversion without asking proof parameters to reduce.

    This is the target of typed worker reflection and is equivalent to the
    comparison abstraction used by constructor well-formedness. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping PCUICCumulativitySpec PCUICWfUniverses PCUICClosedTyp.
Import PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound.
Import PCUICNestedPositivityTransport PCUICNestedPositivitySpec TemplateNestedPositivityReflection.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Specification.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}.
Definition nested_typed_nonproof (Σ:global_env_ext) Γ t:=
 ∑ A s,typing Σ Γ t A * typing Σ Γ A(tSort s) * (s<>sSProp).
Definition nested_typed_uniform_parameters(Σ:global_env_ext) Γ:=
 All2(fun a b=>∑ A,cumulSpec0 typing Σ Γ Conv a b A).
Inductive typed_abstract_nested_constructor (Σ:global_env_ext)(owner marker:inductive)(u:Instance.t)(nrec:nat):
 list term->context->term->term->Type:=
| tanc_closed parameters Γ t:
 no_ind_occ owner.(inductive_mind)t ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ t t
| tanc_recursive parameters Γ args:
 nested_typed_nonproof Σ Γ(tInd owner u args) ->
 nested_typed_uniform_parameters Σ Γ(firstn nrec args)parameters ->
 All(fun t => Box(no_ind_occ owner.(inductive_mind) t))args ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ
   (tInd owner u args)(tInd marker u(skipn nrec args))
| tanc_inductive parameters Γ ind v args outputs:
 nested_typed_nonproof Σ Γ(tInd ind v args) ->
 ind.(inductive_mind)<>owner.(inductive_mind) ->
 All2(typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ)args outputs ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ(tInd ind v args)(tInd ind v outputs)
| tanc_product parameters Γ na sa sb A B A' B':
 nested_typed_nonproof Σ Γ(tProd na sa sb A B) ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
 typed_abstract_nested_constructor Σ owner marker u nrec(map(lift 1 0)parameters)(vass na sa A::Γ)B B' ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ(tProd na sa sb A B)(tProd na sa sb A' B')
| tanc_lambda parameters Γ na sa sb A B b A' b':
 nested_typed_nonproof Σ Γ(tLambda na sa sb A B b) ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
 typed_abstract_nested_constructor Σ owner marker u nrec(map(lift 1 0)parameters)(vass na sa A::Γ)b b' ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ(tLambda na sa sb A B b)(tLambda na sa sb A' B b')
| tanc_reduction parameters Γ t next output:
 nested_typed_nonproof Σ Γ t ->
 positivity_reduction Σ Γ t next ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ next output ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ t output.
End Specification.
Section Restoration.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ).
(** The shared specification is independent of the environment induction's
    auxiliary typing predicate. Reflexive comparisons encode the same typing
    evidence as the concrete PCUIC nonproof witness. *)
Lemma nested_typed_nonproof_to_comparison Γ t:
 nested_typed_nonproof Σ Γ t -> nested_comparison_nonproof(cumulSpec0 typing)Σ Γ t.
Proof.
 intros[A[s[[typed sorted]nonproof]]]. exists A,s.
 split;[split;now apply cumul_Refl|exact (box nonproof)].
Qed.
Lemma nested_comparison_nonproof_to_typed Γ t:
 nested_comparison_nonproof(cumulSpec0 typing)Σ Γ t -> nested_typed_nonproof Σ Γ t.
Proof.
 intros[A[s[[typed sorted]nonproof]]]. exists A,s.
 split;[split|exact (unbox nonproof)].
 - exact(cumul_typing wfΣ _ _ _ _ _ typed).1.
 - exact(cumul_typing wfΣ _ _ _ _ _ sorted).1.
Qed.
Theorem nested_typed_abstraction_to_common owner marker u nrec:
 forall parameters Γ source output,
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 comparison_abstract_nested_constructor(cumulSpec0 typing)Σ owner marker u nrec parameters Γ source output.
Proof.
 fix transport 5. intros parameters Γ source output abstracted.
 destruct abstracted as[parameters Γ t absent|
   parameters Γ args nonproof uniform absent|
   parameters Γ ind inst args outputs nonproof foreign children|
   parameters Γ na sa sb A B A' B' nonproof domain codomain|
   parameters Γ na sa sb A B b A' b' nonproof domain body|
   parameters Γ t next output nonproof reduced rest].
 - now apply canc_closed.
 - apply canc_recursive;[now apply nested_typed_nonproof_to_comparison|exact uniform|exact absent].
 - apply canc_inductive;[now apply nested_typed_nonproof_to_comparison|exact foreign|].
   clear nonproof. revert args outputs children. fix pairs 3. intros xs ys children.
   destruct children;constructor;[eapply transport|eapply pairs];eassumption.
 - apply canc_product;[now apply nested_typed_nonproof_to_comparison|eapply transport|eapply transport];eassumption.
 - apply canc_lambda;[now apply nested_typed_nonproof_to_comparison|eapply transport|eapply transport];eassumption.
 - eapply canc_reduction;[now apply nested_typed_nonproof_to_comparison|exact reduced|eapply transport;exact rest].
Qed.
Theorem nested_common_abstraction_to_typed owner marker u nrec:
 forall parameters Γ source output,
 comparison_abstract_nested_constructor(cumulSpec0 typing)Σ owner marker u nrec parameters Γ source output ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output.
Proof.
 fix transport 5. intros parameters Γ source output abstracted.
 destruct abstracted as[parameters Γ t absent|
   parameters Γ args nonproof uniform absent|
   parameters Γ ind inst args outputs nonproof foreign children|
   parameters Γ na sa sb A B A' B' nonproof domain codomain|
   parameters Γ na sa sb A B b A' b' nonproof domain body|
   parameters Γ t next output nonproof reduced rest].
 - now apply tanc_closed.
 - apply tanc_recursive;[now apply nested_comparison_nonproof_to_typed|exact uniform|exact absent].
 - apply tanc_inductive;[now apply nested_comparison_nonproof_to_typed|exact foreign|].
   clear nonproof. revert args outputs children. fix pairs 3. intros xs ys children.
   destruct children;constructor;[eapply transport|eapply pairs];eassumption.
 - apply tanc_product;[now apply nested_comparison_nonproof_to_typed|eapply transport|eapply transport];eassumption.
 - apply tanc_lambda;[now apply nested_comparison_nonproof_to_typed|eapply transport|eapply transport];eassumption.
 - eapply tanc_reduction;[now apply nested_comparison_nonproof_to_typed|exact reduced|eapply transport;exact rest].
Qed.
Lemma nested_typed_uniform_arguments_conversion Γ nrec args parameters
 (uniform:nested_typed_uniform_parameters Σ Γ(firstn nrec args)parameters):
 All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)
 args(parameters++skipn nrec args).
Proof.
 assert(prefix:All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)
   (firstn nrec args)parameters).
 { eapply All2_impl;[exact uniform|]. intros a b[T converted]A typed.
   exact(conversion_retype wfΣ converted typed). }
 assert(tail:All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)
   (skipn nrec args)(skipn nrec args)).
 { apply All2_refl. intros a A typed. now apply cumul_Refl. }
 pose proof(All2_app _ _ _ _ _ _ _ prefix tail)as compared.
 now rw firstn_skipn in compared.
Qed.
Theorem nested_typed_abstraction_restoration owner marker u nrec
 (fresh:lookup_env Σ marker.(inductive_mind)=None):
 forall parameters Γ source output,
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall T,typing Σ Γ source T -> no_ind_occ marker.(inductive_mind)source ->
 cumulSpec0 typing Σ Γ Conv source(nested_restore_marker marker owner parameters output)T.
Proof.
 fix restore 5. intros parameters Γ source output abstraction T typed missing.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args nonproof uniform absent
 |parameters Γ ind inst args outputs nonproof foreign fields
 |parameters Γ na sa sb A B A' B' nonproof domain body
 |parameters Γ na sa sb A B b A' b' nonproof domain body
 |parameters Γ t next output nonproof reduction rest].
 - rw (nested_restore_marker_absent marker owner t parameters missing). now apply cumul_Refl.
 - cbn[nested_restore_marker]. rw eqb_refl.
   assert(arguments:All(no_ind_occ marker.(inductive_mind))args).
   { cbn in missing. apply andb_and in missing as [_ free]. now apply forallb_All. }
   assert(unchanged:map(nested_restore_marker marker owner parameters)(skipn nrec args)=skipn nrec args).
   { transitivity(map(fun x:term=>x)(skipn nrec args));[|apply map_id].
     apply map_ext_in. intros arg member.
     destruct(All_In _ _ _ member (All_skipn (n:=nrec) arguments))as[free].
     now apply nested_restore_marker_absent. }
   rw unchanged. eapply(nested_inductive_arguments_conversion wfΣ hInj hHeads);[exact typed|].
   now apply nested_typed_uniform_arguments_conversion.
 - cbn[nested_restore_marker].
   assert(different:ind<>marker).
   { intro same;subst ind. cbn in missing. rw eqb_refl in missing. discriminate. }
   destruct(eqb_specT ind marker);[contradiction|].
   eapply(nested_inductive_arguments_conversion wfΣ hInj hHeads);[exact typed|].
   cbn in missing. apply andb_and in missing as [_ free]. apply forallb_All in free.
   clear typed nonproof foreign different n. revert free.
   induction fields as[|arg out args outputs child children ih];intro free;cbn;[constructor|].
   destruct(nested_all_uncons free)as[head tail]. constructor.
   + intros A typed. exact(restore _ _ _ _ child _ typed head).
   + now apply ih.
 - cbn in missing. apply andb_and in missing as[freeA freeB]. cbn[nested_restore_marker].
   pose proof(annotated_prod_decl typed)as dom_typed.
   pose proof(inversion_Prod_codom typed)as body_typed.
   pose proof(restore _ _ _ _ domain _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body _ body_typed freeB)as cB.
   assert(compared:cumulSpec0 typing Σ Γ Conv(tProd na sa sb A B)
     (tProd na sa sb(nested_restore_marker marker owner parameters A')
       (nested_restore_marker marker owner(map(lift 1 0)parameters)B'))
     (tSort(Sort.sort_of_product sa sb))).
   { eapply cumul_Prod;[reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact dom_typed|exact cA|exact cB].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ body_typed). }
   exact(conversion_retype wfΣ compared typed).
 - cbn in missing. apply andb_and in missing as[freeA freeb]. cbn[nested_restore_marker].
   destruct(ComputationalSoundness.annotated_lambda_parts typed)as[dom_typed[cod_typed body_typed]].
   pose proof(restore _ _ _ _ domain _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body _ body_typed freeb)as cb.
   assert(compared:cumulSpec0 typing Σ Γ Conv(tLambda na sa sb A B b)
     (tLambda na sa sb(nested_restore_marker marker owner parameters A')B
       (nested_restore_marker marker owner(map(lift 1 0)parameters)b'))(tProd na sa sb A B)).
   { eapply cumul_Lambda;[reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact dom_typed|exact cA| |exact cb].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ cod_typed).
     - now apply cumul_Refl. }
   exact(conversion_retype wfΣ compared typed).
 - pose proof(positivity_reduction_typing wfΣ hInj hHeads _ _ _ reduction _ typed)as next_typed.
   pose proof(nested_no_ind_occ_reduction wfΣ marker.(inductive_mind) fresh _ _ _ reduction missing)as next_missing.
   pose proof(restore _ _ _ _ rest _ next_typed next_missing)as compared.
   eapply cumul_Trans;[exact(typing_closed_context typed)| |exact compared].
   exact(nested_head_reduction_comparison wfΣ hInj hHeads _ _ _ reduction _ typed).
Qed.

Corollary nested_fresh_typed_abstraction_restoration owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (typed:typing Σ Γ source T):
 cumulSpec0 typing Σ Γ Conv source(nested_restore_marker marker owner parameters output)T.
Proof.
 eapply nested_typed_abstraction_restoration;[exact fresh|exact abstraction|exact typed|].
 eapply typing_undeclared_inductive_absent;eassumption.
Qed.
Corollary nested_fresh_typed_abstraction_restoration_typing owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (typed:typing Σ Γ source T):
 typing Σ Γ(nested_restore_marker marker owner parameters output)T.
Proof.
 eapply cumul_typing;[exact wfΣ|].
 eapply nested_fresh_typed_abstraction_restoration;eassumption.
Qed.
End Restoration.

Import PCUICNormalCertificate PCUICNormalComplete.
Section ProofOpacity.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ).
Lemma nested_typed_nonproof_excludes_proof Γ t P
 (nonproof:nested_typed_nonproof Σ Γ t)(proof:typing Σ Γ t P)
 (proposition:typing Σ Γ P(tSort sSProp)):False.
Proof.
 destruct nonproof as[A[s[[typed sorted]different]]].
 eapply(term_relevance_unique wfΣ hNorm hInj typed proof).
 - exists s. split;[exact sorted|]. constructor. destruct s;cbn in *;try congruence;reflexivity.
 - exists sSProp. split;[exact proposition|constructor;reflexivity].
Qed.
Theorem nested_typed_proof_abstraction_identity owner marker u nrec parameters Γ t output P
 (abstracted:typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ t output):
 typing Σ Γ t P -> typing Σ Γ P(tSort sSProp) -> output=t.
Proof.
 destruct abstracted;intros typed sorted;[reflexivity|..].
 all: exfalso;eapply nested_typed_nonproof_excludes_proof;eassumption.
Qed.
Theorem nested_common_proof_abstraction_identity owner marker u nrec parameters Γ t output P
 (abstracted:comparison_abstract_nested_constructor(cumulSpec0 typing)
   Σ owner marker u nrec parameters Γ t output):
 typing Σ Γ t P -> typing Σ Γ P(tSort sSProp) -> output=t.
Proof.
 apply(nested_typed_proof_abstraction_identity owner marker u nrec parameters Γ t output P).
 eapply nested_common_abstraction_to_typed;[exact wfΣ|exact abstracted].
Qed.
End ProofOpacity.
Lemma nested_uniform_proof_parameter {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 Σ Γ p q P(typed_p:typing Σ Γ p P)(typed_q:typing Σ Γ q P)
 (sorted:typing Σ Γ P(tSort sSProp)):
 nested_typed_uniform_parameters Σ Γ[p][q].
Proof.
 constructor;[|constructor]. exists P. apply cumul_PI;[exact typed_p|exact typed_q|].
 exists sSProp. split;[exact sorted|constructor;reflexivity].
Qed.

(** * PCUICNestedPositivityRestorationUniverses *)

(** Restoring a marker commutes with universe instantiation when its omitted
    parameter prefix is instantiated as well, including every binder and cache
    retained by restoration. This equation is structural and needs no typing. *)
Import utils.
Import BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICClosed.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_restoration_instance_parameters instance parameters n:
 map(subst_instance instance)(map(lift n 0)parameters)=
 map(lift n 0)(map(subst_instance instance)parameters).
Proof. rw !map_map. apply map_ext. intro t. apply subst_instance_lift. Qed.
Lemma nested_restoration_instance_parameters_comp instance parameters n:
 map(fun t=>lift n 0(subst_instance instance t))parameters=
 map(subst_instance instance)(map(lift n 0)parameters).
Proof. rw !map_map. apply map_ext. intro t. symmetry. apply subst_instance_lift. Qed.
Lemma nested_restore_marker_instance marker owner t:
 forall instance parameters,
 nested_restore_marker marker owner(map(subst_instance instance)parameters)(subst_instance instance t)=
 subst_instance instance(nested_restore_marker marker owner parameters t).
Proof.
 induction t using term_forall_list_ind;intros instance parameters;cbn;
 unfold map_def,map_branch,map_predicate in *;cbn in *;
 rw ?map_map ?length_map;try solve[solve_all;repeat progress(f_equal;solve_all);
   try now rw -nested_restoration_instance_parameters].
 all: try solve[destruct(eqb_spec i marker);cbn;rw ?map_app ?map_map;f_equal;solve_all].
 all: try solve[destruct p as[tag primitive];destruct tag;cbn in *;try reflexivity;
   destruct primitive;cbn in *;solve_all;repeat progress(f_equal;solve_all)].
 all: unfold map_def_su in *;cbn in *;
   rw ?nested_restoration_instance_parameters_comp;
   try solve[solve_all;repeat progress(f_equal;solve_all)].
 all: try solve[f_equal;eauto].
 - assert(mapped:map(fun x=>nested_restore_marker marker owner(map(subst_instance instance)parameters)(subst_instance instance x))args
      =map(fun x=>subst_instance instance(nested_restore_marker marker owner parameters x))args).
   { apply map_ext_in. intros x member. destruct(All_In _ _ _ member X)as[ih]. apply ih. }
   destruct(eqb_spec i marker);cbn;rw ?map_app ?map_map mapped;reflexivity.
 - destruct p;cbn in *;f_equal;solve_all;f_equal;solve_all;cbn in *;
     rw ?nested_restoration_instance_parameters_comp;try solve[eauto].
   all: match goal with
   | ih:forall (u:Instance.t)(values:list term), _ |- _ = subst_instance ?u (nested_restore_marker _ _ (map(lift ?n 0)?values)?body) =>
      let result:=fresh "result" in
      pose proof(ih u(map(lift n 0)values))as result;
      rw map_map in result;exact result
   end.
 - f_equal. solve_all. unfold map_def_su in *. cbn in *. f_equal;try solve[eauto].
   all: match goal with
   | ih:forall (u:Instance.t)(values:list term), _ |- _ = subst_instance ?u (nested_restore_marker _ _ (map(lift ?n 0)?values)?body) =>
      let result:=fresh "result" in
      pose proof(ih u(map(lift n 0)values))as result;
      rw map_map in result;exact result
   end.
 - f_equal. solve_all. unfold map_def_su in *. cbn in *. f_equal;try solve[eauto].
   all: match goal with
   | ih:forall (u:Instance.t)(values:list term), _ |- _ = subst_instance ?u (nested_restore_marker _ _ (map(lift ?n 0)?values)?body) =>
      let result:=fresh "result" in
      pose proof(ih u(map(lift n 0)values))as result;
      rw map_map in result;exact result
   end.
Qed.

(** * PCUICNestedPositivityRestorationSubstitution *)

(** Restoration respects lifting and substitution of marker-free values. The
    freshness restriction keeps retained annotation caches unchanged. Instantiating
    a smashed formal prefix gives exactly the selected actual prefix, including
    parameters with local definitions. Substitution by marker-containing values
    and arbitrary symbolic reduction simulation require separate arguments. *)
Import utils.
Import BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed PCUICCaseInstantiation PCUICSigmaCalculus PCUICContextSubst PCUICCtxInst PCUICSubstitution PCUICUnivSubst.
Import PCUICNestedPositivitySpec.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_restoration_lift_parameters n k b parameters:
 map(fun t=>lift b 0(lift n k t))parameters=
 map(lift n(b+k))(map(lift b 0)parameters).
Proof.
 rw map_map. apply map_ext. intro t. rw permute_lift;[lia|]. now rw Nat.add_comm.
Qed.
Ltac restoration_lift_ih :=
 match goal with
 | ih:forall (n k:nat)(parameters:list term), _ |- _ =lift ?n ?k(nested_restore_marker _ _ ?parameters ?body)=>
   let result:=fresh "result" in pose proof(ih n k parameters)as result;
   rw ?map_map in result;exact result
 end.
Lemma nested_restore_marker_lift marker owner t:
 forall n k parameters,
 nested_restore_marker marker owner(map(lift n k)parameters)(lift n k t)=
 lift n k(nested_restore_marker marker owner parameters t).
Proof.
 induction t using term_forall_list_ind;intros amount cutoff parameters;cbn;
 unfold map_def,map_branch,map_predicate in *;cbn in *;
 rw ?map_map ?length_map ?nested_restoration_lift_parameters;
 try solve[solve_all;repeat progress(f_equal;solve_all);try restoration_lift_ih].
 - assert(mapped:map(fun x=>nested_restore_marker marker owner(map(lift amount cutoff)parameters)(lift amount cutoff x))args
      =map(fun x=>lift amount cutoff(nested_restore_marker marker owner parameters x))args).
   { apply map_ext_in. intros x member. destruct(All_In _ _ _ member X)as[ih]. apply ih. }
   destruct(eqb_spec i marker);cbn;rw ?map_app ?map_map mapped;reflexivity.
 - unfold map_predicate_k,map_branch_k in *. cbn in *. destruct p;cbn in *;f_equal;solve_all;f_equal;solve_all;cbn in *;
   rw ?length_map ?nested_restoration_lift_parameters;try solve[eauto];try restoration_lift_ih.
Qed.

Lemma nested_restoration_substitution_parameters values k b parameters:
 map(fun t=>lift b 0(subst values k t))parameters=
 map(subst values(b+k))(map(lift b 0)parameters).
Proof.
 rw map_map. apply map_ext. intro t. rw commut_lift_subst_rec;[lia|]. now rw Nat.add_comm.
Qed.
Ltac restoration_substitution_ih :=
 match goal with
 | ih:forall (values:list term)(k:nat)(parameters:list term), _ |- _ =subst ?values ?k(nested_restore_marker _ _ ?parameters ?body)=>
   let result:=fresh "result" in pose proof(ih values k parameters)as result;
   rw ?map_map in result;apply result;assumption
 end.
Lemma nested_restore_marker_substitution marker owner t:
 forall values k parameters,
 All(no_ind_occ marker.(inductive_mind))values ->
 nested_restore_marker marker owner(map(subst values k)parameters)(subst values k t)=
 subst values k(nested_restore_marker marker owner parameters t).
Proof.
 induction t using term_forall_list_ind;intros values cutoff parameters free;cbn;
 unfold map_def,map_branch,map_predicate in *;cbn in *;
 rw ?map_map ?length_map ?nested_restoration_substitution_parameters;
 try solve[solve_all;repeat progress(f_equal;solve_all);try restoration_substitution_ih].
 - destruct(leb cutoff n);cbn;[|reflexivity].
   destruct(nth_error values(n-cutoff))as[value|]eqn:selected;cbn;[|reflexivity].
   apply nested_restore_marker_absent. rw no_ind_occ_lift.
   exact(nth_error_all selected free).
 - assert(mapped:map(fun x=>nested_restore_marker marker owner(map(subst values cutoff)parameters)(subst values cutoff x))args
      =map(fun x=>subst values cutoff(nested_restore_marker marker owner parameters x))args).
   { apply map_ext_in. intros x member. destruct(All_In _ _ _ member X)as[ih]. now apply ih. }
   destruct(eqb_spec i marker);cbn;rw ?map_app ?map_map mapped;reflexivity.
 - unfold map_predicate_k,map_branch_k in *. cbn in *. destruct p;cbn in *;
   f_equal;solve_all;f_equal;solve_all;cbn in *;
   rw ?length_map ?nested_restoration_substitution_parameters;try solve[eauto];try restoration_substitution_ih.
Qed.

Lemma nested_restore_marker_constructor_instance marker owner parameters output u actual
 (free:All(no_ind_occ marker.(inductive_mind))actual):
 nested_restore_marker marker owner(map(nested_constructor_instance u actual)parameters)
   (nested_constructor_instance u actual output)=
 nested_constructor_instance u actual(nested_restore_marker marker owner parameters output).
Proof.
 unfold nested_constructor_instance. rw -map_map nested_restore_marker_substitution;
 [now apply All_rev|]. now rw nested_restore_marker_instance.
Qed.
Lemma nested_restoration_actual_prefix u actual parameters nrec
 (count:#|actual|=context_assumptions parameters):
 map(nested_constructor_instance u actual)(firstn nrec(to_extended_list(smash_context [] parameters)))=
 firstn nrec actual.
Proof.
 unfold nested_constructor_instance,to_extended_list. rw -map_map -firstn_map.
 rw PCUICUnivSubst.map_subst_instance_to_extended_list_k -firstn_map.
 f_equal. apply context_subst_subst_to_extended_list_k.
 apply context_subst_assumption_context;[apply assumption_context_smash_nil|].
 rw smash_context_length. cbn. lia.
Qed.
Theorem nested_restore_marker_actual_instance marker owner parameters output u actual nrec
 (count:#|actual|=context_assumptions parameters)
 (free:All(no_ind_occ marker.(inductive_mind))actual):
 nested_restore_marker marker owner(firstn nrec actual)(nested_constructor_instance u actual output)=
 nested_constructor_instance u actual
   (nested_restore_marker marker owner(firstn nrec(to_extended_list(smash_context [] parameters)))output).
Proof.
 rw -(nested_restoration_actual_prefix u actual parameters nrec count).
 now apply nested_restore_marker_constructor_instance.
Qed.

(** * PCUICNestedPositivityRestorationComputation *)

(** Restoration commutes computationally with arbitrary substitution, including
    inserted markers. Cached annotations are compared by their skeletons.
    All selected rules except constructor-case contraction are simulated,
    including fix/cofix unfolding and congruences; chains retain that explicit
    restriction. RestorationReduction completes the case-contraction rule and
    removes that restriction. No endpoint typing is required for simulation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICPositivityReduction PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed PCUICGuardSpecification PCUICTyping.
Import PCUICNestedPositivitySpec.
Import ssreflect ssrbool Lia.
Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma nested_restore_prefix_lifts b k parameters:
 map(lift b 0)(map(lift k 0)parameters)=map(lift(b+k)0)parameters.
Proof. rw map_map. apply map_ext. intro t. apply simpl_lift;lia. Qed.
Lemma nested_restore_prefix_lifts_comp b k parameters:
 map(fun t=>lift b 0(lift k 0 t))parameters=map(lift(b+k)0)parameters.
Proof. rw -(map_map (lift k 0) (lift b 0)). apply nested_restore_prefix_lifts. Qed.
Lemma nested_restore_prefix_substitution values k parameters:
 map(subst values k)(map annotation_skeleton(map(lift(k+#|values|)0)parameters))=
 map annotation_skeleton(map(lift k 0)parameters).
Proof.
 rw !map_map. apply map_ext. intro t. rw !annotation_skeleton_lift.
 replace(k+#|values|)with(#|values|+k)by lia. apply simpl_subst_rec;lia.
Qed.
Ltac restored_substitution_child :=
 match goal with
 | ih:forall (values:list term)(k:nat)(parameters:list term), _ |- _ =>
   eapply ih
 end.
Lemma nested_restore_marker_computational_substitution marker owner t:
 forall values k parameters,
 annotation_skeleton(nested_restore_marker marker owner(map(lift k 0)parameters)(subst values k t))=
 subst(map(fun value=>annotation_skeleton(nested_restore_marker marker owner parameters value))values)k
  (annotation_skeleton(nested_restore_marker marker owner(map(lift(k+#|values|)0)parameters)t)).
Proof.
 induction t using term_forall_list_ind;intros values cutoff parameters;cbn;
 unfold map_def,map_def_su,map_predicate_k,map_branch_k in *;cbn in *;
 rw ?map_map ?length_map ?nested_restore_prefix_lifts_comp ?nested_restore_prefix_lifts;
 try solve[solve_all;repeat progress(f_equal;solve_all);try restored_substitution_child].
 - destruct(leb cutoff n);cbn;[|reflexivity]. rw nth_error_map.
   destruct(nth_error values(n-cutoff))as[value|]eqn:selected;cbn;
   [rw nested_restore_marker_lift annotation_skeleton_lift;reflexivity|now rw ?length_map].
 - assert(mapped:map(fun x=>annotation_skeleton(nested_restore_marker marker owner(map(lift cutoff 0)parameters)(subst values cutoff x)))args=
    map(fun x=>subst(map(fun value=>annotation_skeleton(nested_restore_marker marker owner parameters value))values)cutoff
      (annotation_skeleton(nested_restore_marker marker owner(map(lift(cutoff+#|values|)0)parameters)x)))args).
   { apply map_ext_in. intros x member. destruct(All_In _ _ _ member X)as[ih]. apply ih. }
   destruct(eqb_spec i marker);cbn;rw ?map_app ?map_map mapped;[|reflexivity].
   f_equal. f_equal.
   pose proof(nested_restore_prefix_substitution
     (map(fun value=>annotation_skeleton(nested_restore_marker marker owner parameters value))values)
     cutoff parameters)as normalized.
   rw !map_map length_map in normalized. exact(eq_sym normalized).

 - destruct p;cbn in *;unfold erased_context;rw ?map_map ?length_map;
   f_equal;solve_all;f_equal;solve_all;cbn in *;
   rw ?length_map ?nested_restore_prefix_lifts_comp ?nested_restore_prefix_lifts;
   try solve[eauto];try restored_substitution_child.
 all: cbn[id];rw !Nat.add_assoc;restored_substitution_child.
Qed.

Lemma nested_restore_marker_beta_substitution marker owner parameters body value:
 annotation_skeleton(subst0[nested_restore_marker marker owner parameters value]
   (nested_restore_marker marker owner(map(lift 1 0)parameters)body))=
 annotation_skeleton(nested_restore_marker marker owner parameters(subst0[value]body)).
Proof.
 pose proof(nested_restore_marker_computational_substitution marker owner body [value] 0 parameters)as same.
 rw map_lift0 in same. rw annotation_skeleton_subst. cbn in same |- *. now symmetry.
Qed.
Section Simulation.
Context {cf:checker_flags}(Σ:global_env_ext)(marker owner:inductive)(parameters:list term).
Lemma nested_restored_beta_step Γ na sa sb A B na' sa' sb' A' B' body value:
 ∑ next,positivity_step Σ Γ
   (nested_restore_marker marker owner parameters
    (tApp na sa sb A B(tLambda na' sa' sb' A' B' body)value))next *
   (annotation_skeleton next=
    annotation_skeleton(nested_restore_marker marker owner parameters(subst0[value]body))).
Proof.
 exists(subst0[nested_restore_marker marker owner parameters value]
   (nested_restore_marker marker owner(map(lift 1 0)parameters)body)).
 split;[apply pos_beta|apply nested_restore_marker_beta_substitution].
Qed.
Lemma nested_restored_zeta_step Γ na s value A body B:
 ∑ next,positivity_step Σ Γ
   (nested_restore_marker marker owner parameters(tLetIn na s value A body B))next *
   (annotation_skeleton next=
    annotation_skeleton(nested_restore_marker marker owner parameters(subst0[value]body))).
Proof.
 exists(subst0[nested_restore_marker marker owner parameters value]
   (nested_restore_marker marker owner(map(lift 1 0)parameters)body)).
 split;[apply pos_zeta|apply nested_restore_marker_beta_substitution].
Qed.
End Simulation.

Lemma nested_restore_marker_fix_spine marker owner parameters t:
 fix_spine(nested_restore_marker marker owner parameters t)=fix_spine t.
Proof.
 induction t using term_forall_list_ind;cbn[nested_restore_marker];try reflexivity.
 - now rw !fix_spine_app.
 - destruct(eqb_spec i marker);reflexivity.
Qed.
Section SelectedSimulation.
Context {cf:checker_flags}(Σ:global_env_ext)(marker owner:inductive)(parameters:list term).
Lemma nested_restored_projection_step Γ p u pars s inst args value
 (selected:nth_error args (p.(proj_npars)+p.(proj_arg))=Some value):
 positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tProj p u pars s(tConstruct p.(proj_ind) 0 inst args)))
  (nested_restore_marker marker owner parameters value).
Proof. apply pos_proj. now rw nth_error_map selected. Qed.
Lemma nested_restored_application_step Γ na sa sb A B f f' arg reduced
 (not_fix:fix_spine f=false)
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters f)reduced)
 (same:annotation_skeleton reduced=annotation_skeleton(nested_restore_marker marker owner parameters f')):
 ∑ next,positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tApp na sa sb A B f arg))next *
  (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters(tApp na sa sb A B f' arg))).
Proof.
 exists(tApp na sa sb A B reduced(nested_restore_marker marker owner parameters arg)). split.
 - apply pos_step_app;[now rw nested_restore_marker_fix_spine|exact step].
 - cbn. now rw same.
Qed.
Lemma nested_restored_case_step Γ ci p c c' branches reduced mdecl idecl
 (declared:lookup_inductive Σ ci.(ci_ind)=Some(mdecl,idecl))
 (relevant:idecl.(ind_relevance)=Relevant)
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters c)reduced)
 (same:annotation_skeleton reduced=annotation_skeleton(nested_restore_marker marker owner parameters c')):
 ∑ next,positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tCase ci p c branches))next *
  (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters(tCase ci p c' branches))).
Proof.
 cbn[nested_restore_marker]. eexists. split;[eapply pos_step_case;eassumption|]. cbn. now rw same.
Qed.
Lemma nested_restored_projection_congruence Γ p u pars s c c' reduced
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters c)reduced)
 (same:annotation_skeleton reduced=annotation_skeleton(nested_restore_marker marker owner parameters c')):
 ∑ next,positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tProj p u pars s c))next *
  (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters(tProj p u pars s c'))).
Proof.
 cbn[nested_restore_marker]. eexists. split;[now apply pos_step_proj|]. cbn. now rw same.
Qed.
Context {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}(wfΣ:wf Σ)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Lemma nested_restored_delta_step Γ name u declaration body
 (declared:declared_constant Σ name declaration)(value:declaration.(cst_body)=Some body)
 (closed:closed body):
 positivity_step Σ Γ(nested_restore_marker marker owner parameters(tConst name u))
   (nested_restore_marker marker owner parameters(subst_instance u body)).
Proof.
 rw (nested_restore_marker_absent marker owner (subst_instance u body) parameters).
 - rw no_ind_occ_subst_instance. eapply declared_constant_body_fresh_absent;
     [exact wfΣ| |exact declared|exact value]. now apply fresh_global_iff_lookup_global_None.
 - apply pos_delta with(decl:=declaration);try assumption.
   exact(declared_constant_to_gen (wfΣ:=wfΣ) declared).
Qed.
End SelectedSimulation.

Definition nested_restored_definitions marker owner parameters (defs:mfixpoint):mfixpoint:=
 map(map_def(nested_restore_marker marker owner parameters)
   (nested_restore_marker marker owner(map(lift #|defs| 0)parameters)))defs.
Lemma nested_restore_fix_subst marker owner parameters defs:
 map(nested_restore_marker marker owner parameters)(fix_subst defs)=
 fix_subst(nested_restored_definitions marker owner parameters defs).
Proof.
 unfold fix_subst. change #|nested_restored_definitions marker owner parameters defs| with
 #|map(map_def(nested_restore_marker marker owner parameters)
   (nested_restore_marker marker owner(map(lift #|defs| 0)parameters)))defs|.
 rw length_map. generalize #|defs|. intro n. induction n;cbn;[reflexivity|now rw IHn].
Qed.
Lemma nested_restore_cofix_subst marker owner parameters defs:
 map(nested_restore_marker marker owner parameters)(cofix_subst defs)=
 cofix_subst(nested_restored_definitions marker owner parameters defs).
Proof.
 unfold cofix_subst. change #|nested_restored_definitions marker owner parameters defs| with
 #|map(map_def(nested_restore_marker marker owner parameters)
   (nested_restore_marker marker owner(map(lift #|defs| 0)parameters)))defs|.
 rw length_map. generalize #|defs|. intro n. induction n;cbn;[reflexivity|now rw IHn].
Qed.
Lemma nested_restored_unfold_fix marker owner parameters defs idx narg body
 (unfolds:unfold_fix defs idx=Some(narg,body)):
 ∑ restored,(unfold_fix(nested_restored_definitions marker owner parameters defs)idx=Some(narg,restored)) *
   (annotation_skeleton restored=annotation_skeleton(nested_restore_marker marker owner parameters body)).
Proof.
 unfold unfold_fix in unfolds |- *. unfold nested_restored_definitions at 1. rw nth_error_map.
 destruct(nth_error defs idx)as[d|];[|discriminate]. injection unfolds as <- <-. cbn.
 eexists. split;[reflexivity|].
 pose proof(nested_restore_marker_computational_substitution marker owner d.(dbody)(fix_subst defs)0 parameters)as same.
 rw map_lift0 fix_subst_length in same.
 rw annotation_skeleton_subst -nested_restore_fix_subst map_map. exact(eq_sym same).
Qed.
Lemma nested_restored_unfold_cofix marker owner parameters defs idx narg body
 (unfolds:unfold_cofix defs idx=Some(narg,body)):
 ∑ restored,(unfold_cofix(nested_restored_definitions marker owner parameters defs)idx=Some(narg,restored)) *
   (annotation_skeleton restored=annotation_skeleton(nested_restore_marker marker owner parameters body)).
Proof.
 unfold unfold_cofix in unfolds |- *. unfold nested_restored_definitions at 1. rw nth_error_map.
 destruct(nth_error defs idx)as[d|];[|discriminate]. injection unfolds as <- <-. cbn.
 eexists. split;[reflexivity|].
 pose proof(nested_restore_marker_computational_substitution marker owner d.(dbody)(cofix_subst defs)0 parameters)as same.
 rw map_lift0 cofix_subst_length in same.
 rw annotation_skeleton_subst -nested_restore_cofix_subst map_map. exact(eq_sym same).
Qed.

Definition nested_restored_annot marker owner parameters(a:app_annot):app_annot:=
 mk_app_annot a.(aa_name)a.(aa_sdom)a.(aa_scod)a.(aa_dom)a.(aa_cod)
  (nested_restore_marker marker owner parameters a.(aa_arg)).
Lemma nested_restore_marker_mkApps marker owner parameters t args:
 nested_restore_marker marker owner parameters(mkApps t args)=
 mkApps(nested_restore_marker marker owner parameters t)
   (map(nested_restored_annot marker owner parameters)args).
Proof. induction args in t|-*;cbn;[reflexivity|now rw IHargs]. Qed.
Lemma nested_restored_telescope marker owner parameters t n na:
 telescope_binder n t=Some na ->
 telescope_binder n(nested_restore_marker marker owner parameters t)=Some na.
Proof.
 induction t in parameters,n|-*;cbn;try discriminate.
 - destruct n;cbn;[trivial|apply IHt2].
 - apply IHt3.
Qed.
Lemma nested_restored_fix_relevance marker owner parameters defs idx rel:
 fix_recursive_relevance defs idx=Some rel ->
 fix_recursive_relevance(nested_restored_definitions marker owner parameters defs)idx=Some rel.
Proof.
 unfold fix_recursive_relevance,nested_restored_definitions. rw nth_error_map.
 destruct(nth_error defs idx)as[d|];cbn;[|discriminate].
 destruct(telescope_binder d.(rarg)d.(dtype))as[na|]eqn:found;[|discriminate].
 rw (nested_restored_telescope marker owner parameters _ _ _ found). trivial.
Qed.
Lemma nested_restored_constructor_argument marker owner parameters n args:
 is_constructor n args=true ->
 is_constructor n(map(nested_restore_marker marker owner parameters)args)=true.
Proof.
 unfold is_constructor. rw nth_error_map. destruct(nth_error args n)as[t|];cbn;[|discriminate].
 destruct t;cbn;try discriminate;reflexivity.
Qed.
Section RecursiveSimulation.
Context {cf:checker_flags}(Σ:global_env_ext)(marker owner:inductive)(parameters:list term).
Lemma nested_restored_fix_step Γ defs idx args narg fn
 (relevant:fix_recursive_relevance defs idx=Some Relevant)
 (unfolds:unfold_fix defs idx=Some(narg,fn))
 (constructor:is_constructor narg(map aa_arg args)=true):
 ∑ next,positivity_step Σ Γ(nested_restore_marker marker owner parameters(mkApps(tFix defs idx)args))next *
 (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters(mkApps fn args))).
Proof.
 destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds)as[restored[unfolded same]].
 exists(mkApps restored(map(nested_restored_annot marker owner parameters)args)). split.
 - rw nested_restore_marker_mkApps. eapply pos_fix.
   + now apply nested_restored_fix_relevance.
   + exact unfolded.
   + rw map_map. change(is_constructor narg(map(fun a=>nested_restore_marker marker owner parameters a.(aa_arg))args)=true).
     rw -(map_map aa_arg(nested_restore_marker marker owner parameters)args).
     now apply nested_restored_constructor_argument.
 - rw nested_restore_marker_mkApps !skeleton_mkApps same. reflexivity.
Qed.
Lemma nested_restored_cofix_projection Γ p u pars s defs idx args narg fn
 (unfolds:unfold_cofix defs idx=Some(narg,fn)):
 ∑ next,positivity_step Σ Γ
 (nested_restore_marker marker owner parameters(tProj p u pars s(mkApps(tCoFix defs idx)args)))next *
 (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters(tProj p u pars s(mkApps fn args)))).
Proof.
 destruct(nested_restored_unfold_cofix marker owner parameters _ _ _ _ unfolds)as[restored[unfolded same]].
 exists(tProj p u pars s(mkApps restored(map(nested_restored_annot marker owner parameters)args))). split.
 - cbn[nested_restore_marker]. rw nested_restore_marker_mkApps. now apply pos_cofix_proj with(narg:=narg).
 - cbn[nested_restore_marker annotation_skeleton]. rw nested_restore_marker_mkApps !skeleton_mkApps same. reflexivity.
Qed.
End RecursiveSimulation.

Section FixArgument.
Context {cf:checker_flags}(Σ:global_env_ext)(marker owner:inductive)(parameters:list term).
Lemma nested_restored_fix_argument Γ defs idx pre a suffix value reduced narg fn
 (relevant:fix_recursive_relevance defs idx=Some Relevant)
 (unfolds:unfold_fix defs idx=Some(narg,fn))(position:#|pre|=narg)
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters a.(aa_arg))reduced)
 (same:annotation_skeleton reduced=annotation_skeleton(nested_restore_marker marker owner parameters value)):
 ∑ next,positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(mkApps(tFix defs idx)(pre++a::suffix)))next *
  (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters
    (mkApps(tFix defs idx)(pre++mk_app_annot a.(aa_name)a.(aa_sdom)a.(aa_scod)a.(aa_dom)a.(aa_cod)value::suffix)))).
Proof.
 destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds)as[restored[unfolded matches]].
 exists(mkApps(tFix(nested_restored_definitions marker owner parameters defs)idx)
   (map(nested_restored_annot marker owner parameters)pre++
    mk_app_annot a.(aa_name)a.(aa_sdom)a.(aa_scod)a.(aa_dom)a.(aa_cod)reduced::
    map(nested_restored_annot marker owner parameters)suffix)). split.
 - rw nested_restore_marker_mkApps map_app. cbn[map].
   apply pos_fix_arg with(narg:=narg)(fn:=restored)(a:=nested_restored_annot marker owner parameters a).
   + now apply nested_restored_fix_relevance.
   + exact unfolded.
   + now rw length_map.
   + exact step.
 - rw nested_restore_marker_mkApps !skeleton_mkApps !map_app.
   unfold PCUICNestedPositivitySyntax.PCUICPositivitySkeleton.skeleton_annot,nested_restored_annot;cbn. now rw same.
Qed.
End FixArgument.

(** Proof-only classification: contraction of a constructor case is the
    remaining simulation rule. Congruences recursively inherit this condition. *)
Section SupportedSteps.
Context {cf:checker_flags}(Σ:global_env_ext).
Fixpoint nested_step_without_iota Γ t u(step:positivity_step Σ Γ t u){struct step}:Prop.
Proof.
 destruct step.
 - exact True.
 - exact True.
 - exact True.
 - exact False.
 - exact True.
 - exact True.
 - exact True.
  - match goal with child:positivity_step _ _ _ _ |- _=>exact(nested_step_without_iota _ _ _ child)end.
 - match goal with child:positivity_step _ _ _ _ |- _=>exact(nested_step_without_iota _ _ _ child)end.
 - match goal with child:positivity_step _ _ _ _ |- _=>exact(nested_step_without_iota _ _ _ child)end.
 - match goal with child:positivity_step _ _ _ _ |- _=>exact(nested_step_without_iota _ _ _ child)end.
Defined.
Fixpoint nested_reduction_without_iota Γ t u(reduced:positivity_reduction Σ Γ t u){struct reduced}:Prop.
Proof.
 destruct reduced.
 - exact True.
 - match goal with first:positivity_step _ _ _ _,tail:positivity_reduction _ _ _ _ |- _ =>
     exact(nested_step_without_iota _ _ _ first /\ nested_reduction_without_iota _ _ _ tail) end.
Defined.
End SupportedSteps.

Section StepSimulation.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(marker owner:inductive)(parameters:list term)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Theorem nested_restoration_non_iota_step Γ source target
 (reduced:positivity_step Σ Γ source target):
 nested_step_without_iota Σ _ _ _ reduced ->
 ∑ actual,positivity_step Σ Γ(nested_restore_marker marker owner parameters source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_marker marker owner parameters target)).
Proof.
 induction reduced;cbn[nested_step_without_iota];intro compatible.
 - apply nested_restored_beta_step.
 - apply nested_restored_zeta_step.
 - eexists. split;[eapply nested_restored_delta_step;try eassumption|reflexivity].
   now apply declared_constant_from_gen.
 - contradiction.
 - eapply nested_restored_cofix_projection;eassumption.
 - eexists. split;[eapply nested_restored_projection_step;eassumption|reflexivity].
 - eapply nested_restored_fix_step;eassumption.
 - destruct(IHreduced compatible)as[actual[step same]].
   eapply nested_restored_fix_argument;eassumption.
 - destruct(IHreduced compatible)as[actual[step same]].
   eapply nested_restored_application_step;eassumption.
 - destruct(IHreduced compatible)as[actual[step same]].
   eapply nested_restored_case_step;eassumption.
 - destruct(IHreduced compatible)as[actual[step same]].
   eapply nested_restored_projection_congruence;eassumption.
Qed.
Theorem nested_restoration_non_iota_reduction Γ source target
 (reduced:positivity_reduction Σ Γ source target):
 nested_reduction_without_iota Σ _ _ _ reduced ->
 ∑ actual,positivity_reduction Σ Γ(nested_restore_marker marker owner parameters source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_marker marker owner parameters target)).
Proof.
 induction reduced as[t|t u v first rest ih];intro compatible.
 - eexists. split;[apply pos_red_refl|reflexivity].
 - destruct compatible as[head tail].
   destruct(nested_restoration_non_iota_step _ _ _ first head)as[actual[step same]].
   destruct(ih tail)as[endpoint[chain target_same]].
   destruct(skeleton_reduction_simulation Σ Γ Γ _ _ chain actual(eq_sym same))
     as[endpoint'[followed alignment]].
   exists endpoint'. split;[eapply pos_red_step;eassumption|].
   exact(eq_trans(eq_sym alignment)target_same).
Qed.
End StepSimulation.

(** * PCUICNestedPositivityRestorationReduction *)

(** Restore constructor-case contraction through declaration-derived field lets
    and arbitrary marker-containing actuals. Together with the other structural
    rules, restoration simulates every selected step and chain up to computational
    skeleton equality. Checked declarations and marker freshness suffice; neither
    symbolic endpoint needs a typing judgment. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICCases PCUICClosed PCUICLiftSubst PCUICSigmaCalculus PCUICContextSubst PCUICPositivityReduction PCUICTyping PCUICGuardSpecification.
Import PCUICNestedPositivityTransport PCUICNestedPositivitySpec.
Import ssreflect ssrbool Lia.
Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Definition nested_restore_context marker owner parameters (Γ:context):=
 fold_context_k(fun k=>nested_restore_marker marker owner(map(lift k 0)parameters))Γ.
Lemma nested_restore_context_length marker owner parameters Γ:
 #|nested_restore_context marker owner parameters Γ|=#|Γ|.
Proof. unfold nested_restore_context. apply fold_context_k_length. Qed.
Lemma nested_restored_context_subst marker owner parameters Γ args σ:
 context_subst Γ args σ ->
 context_subst(skeleton_context(nested_restore_context marker owner parameters Γ))
   (map(fun t=>annotation_skeleton(nested_restore_marker marker owner parameters t))args)
   (map(fun t=>annotation_skeleton(nested_restore_marker marker owner parameters t))σ).
Proof.
 intro supplied. induction supplied;unfold nested_restore_context in *;
 rw ?fold_context_k_snoc0;unfold skeleton_context,map_context;cbn;try constructor;try assumption.
 - rw map_app. cbn. constructor. exact IHsupplied.
 - pose proof(nested_restore_marker_computational_substitution marker owner b s 0 parameters)as same.
   rw map_lift0 in same. cbn in same. rw same.
   rw -(context_subst_length supplied). constructor. exact IHsupplied.
Qed.
Lemma nested_restored_iota_context marker owner parameters Γ args body:
 context_assumptions Γ=#|args| ->
 annotation_skeleton(nested_restore_marker marker owner parameters
   (subst0(List.rev args)(expand_lets Γ body)))=
 subst0(List.rev(map(fun t=>annotation_skeleton(nested_restore_marker marker owner parameters t))args))
  (expand_lets(skeleton_context(nested_restore_context marker owner parameters Γ))
   (annotation_skeleton(nested_restore_marker marker owner(map(lift #|Γ| 0)parameters)body))).
Proof.
 intro count. pose proof(mk_ctx_subst_spec count)as supplied.
 pose proof(nested_restored_context_subst marker owner parameters _ _ _ supplied)as mapped.
 rw -(context_subst_subst_expand_lets _ _ _ _ 0 supplied).
 rw -(context_subst_subst_expand_lets _ _ _ _ 0 mapped).
 pose proof(nested_restore_marker_computational_substitution marker owner body (mk_ctx_subst Γ args) 0 parameters)as same.
 rw map_lift0 in same. cbn in same. rw same (context_subst_length supplied). reflexivity.
Qed.
Lemma nested_restored_instantiated_context marker owner parameters actual Γ:
 test_context(no_ind_occ marker.(inductive_mind))Γ ->
 skeleton_context(nested_restore_context marker owner parameters(subst_context actual 0 Γ))=
 skeleton_context(subst_context(map(nested_restore_marker marker owner parameters)actual)0 Γ).
Proof.
 induction Γ as[|[na [b|] T s] Γ ih];intro free;[reflexivity| |];
 apply andb_and in free as[tail head];unfold test_decl in head;cbn in head;
 rw !subst_context_snoc;unfold nested_restore_context;
 rw fold_context_k_snoc0;unfold skeleton_context,map_context;cbn;
 rw ?subst_context_length;unfold subst_decl,map_decl;cbn.
 all: try (apply andb_and in head as[body typ]).
 all: rw ?Nat.add_0_r;f_equal;try exact(ih tail).
 all: unfold map_decl;cbn;f_equal.
 all: try match goal with |- Some _ = Some _ => f_equal end.
 all: match goal with
 | |- annotation_skeleton(nested_restore_marker _ _ _ (subst _ _ ?t)) = _ =>
   assert(absent:no_ind_occ marker.(inductive_mind)t)by assumption;
   rw (nested_restore_marker_computational_substitution marker owner t actual #|Γ| parameters);
   rw (nested_restore_marker_absent marker owner t _ absent) annotation_skeleton_subst map_map;
   reflexivity
 end.
Qed.
Definition nested_restored_predicate marker owner parameters (p:predicate term):predicate term:=
 {|puinst:=p.(puinst);psort:=p.(psort);
   pparams:=map(nested_restore_marker marker owner parameters)p.(pparams);
   pindices:=map(nested_restore_marker marker owner parameters)p.(pindices);pcontext:=p.(pcontext);
   preturn:=nested_restore_marker marker owner(map(lift #|p.(pcontext)| 0)parameters)p.(preturn)|}.
Definition nested_restored_branch marker owner parameters (b:branch term):branch term:=
 {|bcontext:=b.(bcontext);
   bbody:=nested_restore_marker marker owner(map(lift #|b.(bcontext)| 0)parameters)b.(bbody)|}.
Lemma nested_restored_iota marker owner parameters ind md cd npar p args br:
 #|args|=npar+context_assumptions cd.(cstr_args) ->
 test_context(no_ind_occ marker.(inductive_mind))(cstr_branch_context ind md cd) ->
 #|br.(bcontext)|=#|cd.(cstr_args)| ->
 annotation_skeleton(nested_restore_marker marker owner parameters
   (positivity_iota_red ind md cd npar p args br))=
 annotation_skeleton(positivity_iota_red ind md cd npar
   (nested_restored_predicate marker owner parameters p)
   (map(nested_restore_marker marker owner parameters)args)
   (nested_restored_branch marker owner parameters br)).
Proof.
 intros count absent binders. unfold positivity_iota_red.
 rw nested_restored_iota_context.
 1:{ unfold pre_case_branch_context_gen. rw inst_case_context_assumptions
     cstr_branch_context_assumptions length_skipn count. lia. }
 rw annotation_skeleton_subst skeleton_expand_lets.
 cbn -[expand_lets pre_case_branch_context_gen].
 rw ?map_rev ?skipn_map ?map_map. f_equal. f_equal.
 - unfold pre_case_branch_context_gen,inst_case_context.
   rw nested_restored_instantiated_context.
   + now apply nested_instance_context_absent.
   + now rw map_rev.
 - unfold pre_case_branch_context_gen. rw inst_case_context_length cstr_branch_context_length binders.
   reflexivity.
Qed.
Section Iota.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(marker owner:inductive)(parameters:list term)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Lemma nested_restored_iota_step Γ ci k u args p branches br md body cd
 (declared:lookup_inductive Σ ci.(ci_ind)=Some(md,body))
 (relevant:body.(ind_relevance)=Relevant)
 (constructor:nth_error body.(ind_ctors)k=Some cd)
 (branch_found:nth_error branches k=Some br)
 (count:#|args|=ci.(ci_npar)+context_assumptions cd.(cstr_args))
 (parameter_count:#|p.(pparams)|=md.(ind_npars))
 (closed:closedn_ctx md.(ind_npars)(cstr_branch_context ci.(ci_ind) md cd))
 (binders:#|br.(bcontext)|=#|cd.(cstr_args)|):
 ∑ next,positivity_step Σ Γ
   (nested_restore_marker marker owner parameters(tCase ci p(tConstruct ci.(ci_ind) k u args)branches))next *
  (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters
    (positivity_iota_red ci.(ci_ind) md cd ci.(ci_npar) p args br))).
Proof.
 exists(positivity_iota_red ci.(ci_ind) md cd ci.(ci_npar)
   (nested_restored_predicate marker owner parameters p)
   (map(nested_restore_marker marker owner parameters)args)
   (nested_restored_branch marker owner parameters br)). split.
 - eapply pos_iota;try eassumption.
   + now rw nth_error_map branch_found.
   + now rw length_map.
   + cbn. now rw length_map.
 - symmetry. apply nested_restored_iota;try assumption.
   assert(checked:declared_constructor Σ (ci.(ci_ind),k)md body cd).
   { apply declared_constructor_from_gen. split;[now apply lookup_inductive_declared_gen|exact constructor]. }
   destruct(nested_declared_constructor_contexts_fresh wfΣ _ _ _ _ _ _ fresh checked)as[params fields].
   unfold cstr_branch_context. now apply nested_expand_context_absent.
Qed.
End Iota.
Section CompleteSimulation.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(marker owner:inductive)(parameters:list term)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Theorem nested_restoration_step Γ source target
 (reduced:positivity_step Σ Γ source target):
 ∑ actual,positivity_step Σ Γ(nested_restore_marker marker owner parameters source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_marker marker owner parameters target)).
Proof.
 induction reduced.
 - apply nested_restored_beta_step.
 - apply nested_restored_zeta_step.
 - eexists. split;[eapply nested_restored_delta_step;try eassumption|reflexivity].
   now apply declared_constant_from_gen.
 - eapply nested_restored_iota_step;eassumption.
 - eapply nested_restored_cofix_projection;eassumption.
 - eexists. split;[eapply nested_restored_projection_step;eassumption|reflexivity].
 - eapply nested_restored_fix_step;eassumption.
 - destruct IHreduced as[actual[step same]]. eapply nested_restored_fix_argument;eassumption.
 - destruct IHreduced as[actual[step same]]. eapply nested_restored_application_step;eassumption.
 - destruct IHreduced as[actual[step same]]. eapply nested_restored_case_step;eassumption.
 - destruct IHreduced as[actual[step same]]. eapply nested_restored_projection_congruence;eassumption.
Qed.
Theorem nested_restoration_reduction Γ source target
 (reduced:positivity_reduction Σ Γ source target):
 ∑ actual,positivity_reduction Σ Γ(nested_restore_marker marker owner parameters source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_marker marker owner parameters target)).
Proof.
 induction reduced as[t|t u v first rest ih].
 - eexists. split;[apply pos_red_refl|reflexivity].
 - destruct(nested_restoration_step _ _ _ first)as[actual[step same]].
   destruct ih as[endpoint[chain target_same]].
   destruct(skeleton_reduction_simulation Σ Γ Γ _ _ chain actual(eq_sym same))
     as[endpoint'[followed alignment]].
   exists endpoint'. split;[eapply pos_red_step;eassumption|].
   exact(eq_trans(eq_sym alignment)target_same).
Qed.
End CompleteSimulation.
