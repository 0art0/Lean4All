(* Distributed under the terms of the MIT license. *)

(** * PCUICNestedPositivityMarkerChoice *)

(** A constructor-field certificate built with one fresh marker can be reused
    with any other admissible marker. Neither marker needs a typing declaration. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICClosed.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySpec PCUICNestedPositivityTransport
  TemplateNestedPositivityReflection.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySyntax TemplateTelescopeCompleteness.
From MetaRocq.PCUIC Require PCUICConversionBoundary PCUICReflect PCUICConversionChain PCUICSubslet PCUICGlobalEnv PCUICAnnotatedTypingUnique PCUICCaseInstantiation PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping PCUICCumulativitySpec PCUICEquality PCUICWfUniverses PCUICUnivSubst PCUICSigmaCalculus PCUICContextSubst PCUICCtxInst PCUICSubstitution PCUICPositivityReduction PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICCases.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp PCUICContextConversionTyp PCUICSubstCongr.
From Stdlib Require Lia ssreflect ssrbool.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound PCUICNormalCertificate PCUICNormalComplete PCUICChainCollapse
  PCUICErasureSimulation PCUICErasureNormalDeterminism PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require PCUICCertifiedNormalComputation TemplateConversionSimulations.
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

Lemma nested_choice_arguments_erasure args :
 All (fun occurrence_term => Box (no_ind_occ left occurrence_term)) args -> All (fun occurrence_term => Box (no_ind_occ right occurrence_term)) args ->
 All2 lift_erasure (map (nested_map_names f) args) args.
Proof.
 intros hl hr. induction hl as [|a args [first] rest ih]; [constructor|].
 destruct (nested_all_uncons hr) as [[next] tail]. cbn. constructor.
 - exact (nested_swap_fresh_erasure left right a first next).
 - exact (ih tail).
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
   (nested_swap_fresh_erasure left right source source_left source_right)) as [final [abstract_final same_final]].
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
 - apply nested_map_instance_erasure.
   + exact (nested_choice_arguments_erasure actual actual_left actual_right).
   + exact (lift_erasure_trans _ _ _ same_renamed same_final).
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
 {Σ : global_env_ext} (wfΣ : wf Σ) (cmp:global_env_ext->context->term->term->term->Type) (kn : kername) (md : mutual_inductive_body)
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

Lemma comparison_choice_arguments_erasure args :
 All (fun occurrence_term => Box (no_ind_occ left occurrence_term)) args -> All (fun occurrence_term => Box (no_ind_occ right occurrence_term)) args ->
 All2 lift_erasure (map (nested_map_names f) args) args.
Proof.
 intros hl hr. induction hl as [|a args [first] rest ih]; [constructor|].
 destruct (nested_all_uncons hr) as [[next] tail]. cbn. constructor.
 - exact (nested_swap_fresh_erasure left right a first next).
 - exact (ih tail).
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
 - apply nested_map_instance_erasure.
   + exact (comparison_choice_arguments_erasure actual actual_left actual_right).
   + exact same_final.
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
 {Σ:global_env_ext} (wfΣ:wf Σ) (cmp:global_env_ext->context->term->term->term->Type) (kn:kername) (md:mutual_inductive_body).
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
Import PCUICReflect PCUICConversionChain PCUICCtxInst PCUICContextSubst.
Import PCUICContextConversionTyp PCUICSubstCongr.
Import PCUICSubstitution PCUICSubslet PCUICGlobalEnv.
Import PCUICChainCollapse PCUICNormalComplete.
Import TemplateTelescopeCompleteness.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Fixpoint nested_restore_marker (marker owner:inductive)(parameters:list term)(t:term):term:=
 match t with
 | tRel _ | tVar _ | tSort _ | tConst _ _ => t
 | tUp s s' A => tUp s s' (nested_restore_marker marker owner parameters A)
 | tUpA T s' f => tUpA T s' (nested_restore_marker marker owner parameters f)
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
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ).
Lemma nested_inductive_arguments_conversion Γ ind u args args' T
 (typed:typing Σ Γ (tInd ind u args)T)
 (related:All2(fun a b=>forall A,typing Σ Γ a A->convSpec0 typing Σ Γ  a b A)args args'):
 convSpec0 typing Σ Γ (tInd ind u args)(tInd ind u args')T.
Proof.
 depind typed.
 - eapply conv_Ind;try first[eassumption|apply wf_local_of_wf_local_c;eassumption].
   + apply cmp_universe_instance_refl. intro level;reflexivity.
   + match goal with inputs:ctx_inst _ _ _ _ |- _ =>
       pose proof(conv_ctx_inst_of_conv_pairs wfΣ _ _ _ _ inputs related)as compared end.
     eapply conv_ctx_inst_impl;[exact compared|]. intros ? ? ? evidence;exact evidence.1.
 - eapply conversion_retype;[exact wfΣ| |eapply type_Conv;eassumption].
   eapply IHtyped1;try reflexivity;eassumption.
 - eapply conversion_retype;[exact wfΣ| |econstructor;eassumption].
   first[eapply IHtyped1|eapply IHtyped2|eapply IHtyped3];try reflexivity;eassumption.
 - eapply conversion_retype;[exact wfΣ| |econstructor;eassumption].
   first[eapply IHtyped1|eapply IHtyped2|eapply IHtyped3];try reflexivity;eassumption.
Qed.

Lemma nested_uniform_arguments_conversion Γ nrec args parameters
 (uniform:All2(positivity_reduction Σ Γ)(firstn nrec args)parameters):
 All2(fun a b=>forall A,typing Σ Γ a A->convSpec0 typing Σ Γ  a b A)
   args (parameters++skipn nrec args).
Proof.
 assert(tail:All2(fun a b=>forall A,typing Σ Γ a A->convSpec0 typing Σ Γ  a b A)
   (skipn nrec args)(skipn nrec args)).
 { apply All2_refl. intros a A typed. now apply conv_Refl. }
 pose proof(All2_app _ _ _ _ _ _ _
   (All2_impl uniform (fun a b reduced=>nested_head_reduction_comparison wfΣ hInj hHeads hNorm Γ a b reduced))
   tail) as compared.
 now rw firstn_skipn in compared.
Qed.


Lemma nested_up_of_trans p q r : up_of p q -> up_of q r -> up_of p r.
Proof. intros pq qr. induction qr;[exact pq|apply up_of_up; exact IHqr|apply up_of_upA; exact IHqr]. Qed.

Lemma nested_up_of_peel p s s' r : up_of p (tUp s s' r) -> p <> tUp s s' r -> up_of p r.
Proof. intros h ne. inversion h; subst; [congruence|assumption]. Qed.
Lemma nested_up_of_peelA p T s' r : up_of p (tUpA T s' r) -> p <> tUpA T s' r -> up_of p r.
Proof. intros h ne. inversion h; subst; [congruence|assumption]. Qed.
Lemma nested_up_of_other p w : up_of p w -> p <> w ->
 (exists s s' r, w = tUp s s' r) \/ (exists T s' r, w = tUpA T s' r).
Proof. intros h ne. destruct h; [congruence|left; eauto|right; eauto]. Qed.
(** Root lifts, of sorts and of arities, are erased (TO_REVIEW.md, 106). *)
Lemma nested_up_of_erased p w :
 up_of p w -> PCUICEraseAnnotations.erase_annotations w = PCUICEraseAnnotations.erase_annotations p.
Proof. induction 1; cbn; congruence. Qed.

(** Note 59: a chain of lifts over [p] collapses to one lift. *)
Lemma nested_up_of_collapse Γ p w :
 forall s0 s, up_of p w -> typing Σ Γ p (tSort s0) -> typing Σ Γ w (tSort s) ->
 leq_sort Σ s0 s × convSpec0 typing Σ Γ  w (tUp s0 s p) (tSort s).
Proof.
 induction w;intros z0 z up tp tw;
 match goal with |- _ × convSpec0 _ _ _  ?w _ _ => destruct(eqb_specT p w)as[same|other] end;
 try(subst p;pose proof(sort_of_type_unique wfΣ hNorm hInj tp tw)as same;split;
   [now apply eq_leq_sort
   |apply conv_Sym;apply conv_up_refl;[exact tp|exact(typing_wf_sort wfΣ tw)|exact same]]);
 try(exfalso;destruct(nested_up_of_other _ _ up other)as[(?&?&?&e)|(?&?&?&e)];discriminate e).
 2:{ exfalso. exact(PCUICErasureNormalDeterminism.upA_not_type wfΣ hNorm hInj tw). }
 match goal with |- leq_sort _ ?x ?y × convSpec0 _ _ _  (tUp ?a ?b ?c) _ _ =>
   rename x into u0, y into u; rename a into v1, b into v1', c into r end. pose proof(nested_up_of_peel _ _ _ _ up other) as up'.
 destruct(PCUICConversionBoundary.inversion_tUp tw)as[tr[wv1' le1]].
 pose proof(type_Up _ _ _ _ _ tr wv1' le1)as tw'.
 pose proof(sort_of_type_unique wfΣ hNorm hInj tw' tw)as same.
 destruct(IHw _ _ up' tp tr)as[le0 c0].
 pose proof(typing_wf_sort wfΣ tp)as wu0. pose proof(typing_wf_sort wfΣ tr)as wv1.
 pose proof(typing_wf_sort wfΣ tw)as wu.
 assert(le01':leq_sort Σ u0 v1') by (etransitivity;eassumption).
 assert(lezs:leq_sort Σ u0 u) by (etransitivity;[exact le01'|now apply eq_leq_sort]).
 split;[exact lezs|].
 eapply conversion_retype;[exact wfΣ| |exact tw].
 eapply conv_Trans;[exact(typing_closed_context tw)| |].
 { eapply conv_Up;[exact wv1|exact wv1'|exact wv1|exact wv1'|apply eq_sort_refl|apply eq_sort_refl
     |exact le1|exact le1|exact c0]. }
 eapply conv_Trans;[exact(typing_closed_context tw)| |].
 { eapply conv_up_up;[exact tp|exact wv1|exact wv1'|exact le0|exact le1]. }
 eapply conv_Up;[exact wu0|exact wv1'|exact wu0|exact wu|apply eq_sort_refl|exact same
   |exact le01'|exact lezs|now apply conv_Refl].
Qed.

(** Note 59 squeeze: a lift chain over [p] sharing a type with [p] converts
    to [p].  With arity lifts in the chain (TO_REVIEW.md, 106) this is lift
    coherence: both terms have one erasure. *)
Lemma nested_up_of_squeeze Γ p w A (up:up_of p w) :
 typing Σ Γ w A -> typing Σ Γ p A -> convSpec0 typing Σ Γ  w p A.
Proof.
 intros tw tp.
 eapply(PCUICCertifiedNormalComputation.erasure_coherence wfΣ hNorm hInj hHeads hComparison).
 - exact(PCUICNormalSound.normal_ctx_move_refl(typing_wf_local tw),eq_refl).
 - exact(nested_up_of_erased _ _ up).
 - exact tw.
 - exact tp.
 - apply PCUICConversionChain.chain_nil.
Qed.

(** Lifting a conversion [a ~ r] through the lifts of [up_of a a']. *)
Lemma nested_up_of_congruence Γ a r (h:forall A,typing Σ Γ a A->convSpec0 typing Σ Γ  a r A) a' :
 up_of a a' -> forall A,typing Σ Γ a' A ->
 ∑ w,up_of r w × typing Σ Γ w A × convSpec0 typing Σ Γ  a' w A.
Proof.
 induction a';intros up A ta';
 match goal with |- ∑ _, _ × _ × convSpec0 _ _ _  ?w _ _ => destruct(eqb_specT a w)as[same|other] end;
 try(subst a;exists r;pose proof(h _ ta')as c;split;[constructor|split;[exact(conv_typing wfΣ _  _ _ _ c).2|exact c]]);
 try(exfalso;destruct(nested_up_of_other _ _ up other)as[(?&?&?&e)|(?&?&?&e)];discriminate e).
 1:{
 match goal with |- ∑ _, _ × _ × convSpec0 _ _ _  (tUp ?x ?y ?z) _ _ => rename x into v, y into v', z into x0 end.
 pose proof(nested_up_of_peel _ _ _ _ up other)as up'.
 destruct(PCUICConversionBoundary.inversion_tUp ta')as[tx[wv' le]].
 match goal with IH:up_of a x0 -> _ |- _ => destruct(IH up' _ tx)as[w0[upw0[tw0 c0]]] end.
 exists(tUp v v' w0).
 assert(c:convSpec0 typing Σ Γ (tUp v v' x0)(tUp v v' w0)A).
 { eapply conversion_retype;[exact wfΣ| |exact ta'].
   eapply conv_Up;[exact(typing_wf_sort wfΣ tx)|exact wv'|exact(typing_wf_sort wfΣ tx)|exact wv'
     |apply eq_sort_refl|apply eq_sort_refl|exact le|exact le|exact c0]. }
 split;[now constructor|split;[exact(conv_typing wfΣ _  _ _ _ c).2|exact c]]. }
 { match goal with |- ∑ _, _ × _ × convSpec0 _ _ _ (tUpA ?x ?y ?z) _ _ => rename x into upT, y into ups, z into x0 end.
   pose proof(nested_up_of_peelA _ _ _ _ up other)as up'.
   destruct(PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts ta')
     as (na0&sA0&sB0&A0&B0&s0&sT0&sU0&eT&tx&T_typed&concl&wf_target&order&up_typed).
   match goal with IH:up_of a x0 -> _ |- _ => destruct(IH up' _ tx)as[w0[upw0[tw0 c0]]] end.
   exists(tUpA upT ups w0).
   assert(c:convSpec0 typing Σ Γ (tUpA upT ups x0)(tUpA upT ups w0)A).
   { eapply conversion_retype;[exact wfΣ| |exact ta'].
     subst upT. eapply conv_UpA.
     - eapply type_UpA; try eassumption; exact (PCUICTyping.typing_tUpA_relevant ta').
     - eapply type_UpA; try eassumption; exact (PCUICTyping.typing_tUpA_relevant ta').
     - apply conv_Refl. exact T_typed.
     - apply eq_sort_refl.
     - exact c0. }
   split;[now constructor|split;[exact(conv_typing wfΣ _  _ _ _ c).2|exact c]]. }
Qed.

Lemma nested_up_reduct_conversion Γ a r (red:up_reduct Σ Γ a r) :
 forall a',up_of a a' -> forall A,typing Σ Γ a' A ->
 ∑ w,up_of r w × typing Σ Γ w A × convSpec0 typing Σ Γ  a' w A.
Proof.
 induction red as [a b reduced|s s' a b red IH|upT s' a b red IH|a b d red1 IH1 red2 IH2];intros a' up A ta'.
 - exact(nested_up_of_congruence Γ a b
     (nested_head_reduction_comparison wfΣ hInj hHeads hNorm Γ a b reduced) a' up A ta').
 - apply IH;[|exact ta']. eapply nested_up_of_trans;[|exact up]. constructor. constructor.
 - apply IH;[|exact ta']. eapply nested_up_of_trans;[|exact up]. constructor. constructor.
 - destruct(IH1 a' up A ta')as[w1[up1[tw1 c1]]].
   destruct(IH2 w1 up1 A tw1)as[w[upw[tw c]]].
   exists w. split;[exact upw|split;[exact tw|]].
   eapply conv_Trans;[exact(typing_closed_context ta')|exact c1|exact c].
Qed.

(** A uniform argument reaching lifts of its parameter converts to it when both share a type. *)
Lemma nested_uniform_pair_conversion Γ a p A0
 (pair:∑ r,up_reduct Σ Γ a r * up_of p r)(ta:typing Σ Γ a A0)(tp:typing Σ Γ p A0) :
 forall A,typing Σ Γ a A->convSpec0 typing Σ Γ  a p A.
Proof.
 intros A ta'. destruct pair as [r[red up]].
 destruct(nested_up_reduct_conversion Γ a r red a (up_of_refl a) A ta')as[w[upw[tw c]]].
 pose proof(chain_retype wfΣ(PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ ta ta')tp)as tpA.
 pose proof(nested_up_of_squeeze Γ p w A(nested_up_of_trans _ _ _ up upw)tw tpA)as squeezed.
 eapply conv_Trans;[exact(typing_closed_context ta')|exact c|exact squeezed].
Qed.

(** Note 71: walk the owner's parameter telescope. Arguments and parameters
    are instances of one telescope; each argument reaches lifts of its parameter. *)
Lemma nested_parameter_walk Γ (base:wf_local Σ Γ) Ξ :
 forall Δ σ args parameters extra,
 wf_local Σ (Γ ,,, Δ ,,, List.rev Ξ) ->
 conv_subslet2 (Σ:=Σ) Γ σ σ Δ Δ ->
 PCUICTyping.ctx_inst (typing Σ) Γ args (subst_telescope σ 0 Ξ) ->
 PCUICTyping.ctx_inst (typing Σ) Γ (parameters ++ extra) (subst_telescope σ 0 Ξ) ->
 All2 (fun a p => ∑ r, up_reduct Σ Γ a r * up_of p r) (firstn #|parameters| args) parameters ->
 All2 (fun a p => forall A, typing Σ Γ a A -> convSpec0 typing Σ Γ  a p A)
   (firstn #|parameters| args) parameters.
Proof.
 induction Ξ as [|d Ξ ih]; intros Δ σ args parameters extra source subs targs tparams pairs.
 - cbn in targs. depelim targs. rw firstn_nil in pairs |- *. depelim pairs. constructor.
 - pose proof (source' := source). cbn [List.rev] in source'. rw /app_context -!app_assoc in source'.
   pose proof (head := (All_local_env_app_inv source').1).
   rw PCUICContextSubst.subst_telescope_cons in targs tparams.
   destruct d as [na [b|] T sd]; cbn in targs, tparams.
   + depelim targs. depelim tparams.
     assert(body:typing Σ Γ (subst0 σ b) (subst0 σ T)).
     { exact (substitution (Δ := []) (conv_subslet2_left subs) (unlift_TermTyp (All_local_env_tip head).2)). }
     apply (ih (Δ ,, vdef na sd b T) (subst0 σ b :: σ) _ _ extra).
     * exact source'.
     * econstructor; [exact subs|exact body|exact body|now apply conv_Refl].
     * rw (PCUICCtxInst.subst_app_telescope [subst0 σ b] σ 0 Ξ). eassumption.
     * rw (PCUICCtxInst.subst_app_telescope [subst0 σ b] σ 0 Ξ). eassumption.
     * exact pairs.
   + destruct parameters as [|p0 parameters];[cbn;constructor|].
     cbn [app] in tparams.
     depelim targs. depelim tparams. cbn [length firstn] in pairs |- *. depelim pairs.
     rename i into a, p0 into p.
     match goal with H:typing _ _ a _ |- _ => rename H into t0 end.
     match goal with H:typing _ _ p _ |- _ => rename H into t2 end.
     match goal with H:∑ r, up_reduct _ _ a r * _ |- _ => rename H into pair end.
     pose proof(nested_uniform_pair_conversion Γ a p _ pair t0 t2)as pairc.
     constructor;[exact pairc|].
     rw -(PCUICCtxInst.subst_app_telescope [a] σ 0 Ξ) in targs.
     rw -(PCUICCtxInst.subst_app_telescope [p] σ 0 Ξ) in tparams.
     pose proof(ctx_inst_telescope_conversion_aux wfΣ Γ base Ξ Ξ (Δ ,, vass na sd T) (Δ ,, vass na sd T)
       (p :: σ) (a :: σ) _ source' source' (conv_ctx_refl source')
       (conv_subslet2_ass _ _ _ _ _ _ _ _ _ _ _ _ _ subs t2 t0 (conv_Sym _ _ _  _ _ _ (pairc _ t0)))
       tparams)as moved.
     apply (ih (Δ ,, vass na sd T) (a :: σ) _ _ extra);
       [exact source'|econstructor;[exact subs|exact t0|exact t0|now apply conv_Refl]|exact targs|exact moved|exact pairs].
Qed.

Lemma nested_ind_typing_inversion Γ ind u args T (typed:typing Σ Γ (tInd ind u args) T):
 ∑ mdecl idecl, declared_inductive Σ ind mdecl idecl ×
   consistent_instance_ext Σ mdecl.(ind_universes) u ×
   PCUICTyping.ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)).
Proof using pc.
 clear wfΣ hInj hHeads hNorm hComparison. depind typed;[do 2 eexists;split;[eassumption|split;eassumption]|..];
 first[eapply IHtyped1|eapply IHtyped2|eapply IHtyped3];try reflexivity;eassumption.
Qed.

(** Note 71: the parameters are a typed instance of a prefix of the owner's
    parameter telescope, in every extension of the context. *)
Definition nested_parameter_instance owner u Γ parameters :=
 ∑ mdecl idecl Ξp Ξr extra, declared_inductive Σ owner mdecl idecl ×
   (List.rev (ind_telescope mdecl idecl u) = Ξp ++ Ξr) ×
   (forall Δ, wf_local Σ (Γ ,,, Δ) ->
     PCUICTyping.ctx_inst (typing Σ) (Γ ,,, Δ) (map (lift0 #|Δ|) (parameters ++ extra)) Ξp).

Lemma nested_parameter_instance_lift owner u Γ parameters d :
 nested_parameter_instance owner u Γ parameters ->
 nested_parameter_instance owner u (d :: Γ) (map (lift 1 0) parameters).
Proof.
 intros (mdecl&idecl&Ξp&Ξr&extra&decl&split&inst).
 exists mdecl,idecl,Ξp,Ξr,(map (lift 1 0) extra). split;[exact decl|split;[exact split|]].
 intros Δ wfl. specialize(inst (Δ ++ [d])).
 rw /app_context -app_assoc /= in inst. rw /app_context in wfl.
 specialize(inst wfl). rw -map_app map_map.
 erewrite map_ext;[rw length_app /= in inst;exact inst|].
 intro t. apply simpl_lift;lia.
Qed.

Lemma nested_firstn_length_firstn {A} n (l:list A) :
 firstn n l = firstn #|firstn n l| l.
Proof. revert l;induction n;intros [|a l];cbn;f_equal;auto. Qed.

Lemma nested_parameter_instance_conversion owner u Γ nrec args parameters T
 (instance:nested_parameter_instance owner u Γ parameters)
 (typed:typing Σ Γ (tInd owner u args) T)
 (uniform:All2 (fun a p => ∑ r, up_reduct Σ Γ a r * up_of p r) (firstn nrec args) parameters):
 All2 (fun a b=>forall A,typing Σ Γ a A->convSpec0 typing Σ Γ  a b A)
   args (parameters ++ skipn nrec args).
Proof.
 destruct instance as (mdecl&idecl&Ξp&Ξr&extra&decl&split&inst).
 destruct(nested_ind_typing_inversion _ _ _ _ _ typed)as(mdecl'&idecl'&decl'&cons&targs).
 assert(same_decl:mdecl'=mdecl /\ idecl'=idecl).
 { pose proof decl as hd1. pose proof decl' as hd2.
   unshelve eapply declared_inductive_to_gen in hd1; tea.
   unshelve eapply declared_inductive_to_gen in hd2; tea.
   exact (PCUICGlobalEnv.declared_inductive_inj hd1 hd2). }
 destruct same_decl;subst mdecl' idecl'.
 pose proof(typing_wf_local typed)as base.
 specialize(inst [] base). cbn in inst. rw (map_ext _ id) in inst;[intro t;apply lift0_id|]. rw map_id in inst.
 rw split in targs. destruct(PCUICCtxInst.ctx_inst_app_inv targs)as[dom _].
 assert(bound:#|parameters| <= context_assumptions Ξp).
 { rw -(ctx_inst_length inst) length_app. lia. }
 assert(same:firstn nrec args=firstn #|parameters| (firstn (context_assumptions Ξp) args)).
 { rw firstn_firstn (Nat.min_l _ _ bound) nested_firstn_length_firstn (All2_length uniform). reflexivity. }
 destruct(PCUICConversionBoundary.conv_boundary_ind_telescope (Σ:=Σ) (Γ:=Γ) base decl cons)as[tele _].
 assert(prefix:wf_local Σ (Γ ,,, [] ,,, List.rev Ξp)).
 { rw -(List.rev_involutive (ind_telescope mdecl idecl u)) split List.rev_app_distr in tele.
   rw /app_context -app_assoc in tele. exact (All_local_env_app_inv tele).1. }
 pose proof(nested_parameter_walk Γ base Ξp [] [] (firstn (context_assumptions Ξp) args) parameters extra prefix (conv_subslet2_nil Γ)) as walk.
 rw PCUICCtxInst.subst_telescope_empty in walk.
 rw same in uniform.
 pose proof(walk dom inst uniform)as head. rw -same in head.
 assert(tail:All2(fun a b=>forall A,typing Σ Γ a A->convSpec0 typing Σ Γ  a b A)
   (skipn nrec args)(skipn nrec args)).
 { apply All2_refl. intros a A ta. now apply conv_Refl. }
 pose proof(All2_app _ _ _ _ _ _ _ head tail)as all. now rw firstn_skipn in all.
Qed.

Theorem nested_abstraction_restoration owner marker u nrec
 (fresh:lookup_env Σ marker.(inductive_mind)=None):
 forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 nested_parameter_instance owner u Γ parameters ->
 forall T,typing Σ Γ source T -> no_ind_occ marker.(inductive_mind)source ->
 convSpec0 typing Σ Γ  source(nested_restore_marker marker owner parameters output)T.
Proof.
 fix restore 5. intros parameters Γ source output abstraction instance T typed missing.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sa sb A B A' B' domain body
 |parameters Γ na sa sb A B b A' b' domain body
 |parameters Γ t next output reduction rest
 |parameters Γ s s' A A' inner |
 parameters Γ upT ups upf upf' inner].
 - rw (nested_restore_marker_absent marker owner t parameters missing). now apply conv_Refl.
 - cbn[nested_restore_marker]. rw eqb_refl.
   assert(arguments:All(no_ind_occ marker.(inductive_mind))args).
   { cbn in missing. apply andb_and in missing as [_ free]. now apply forallb_All. }
   assert(unchanged:map(nested_restore_marker marker owner parameters)(skipn nrec args)=skipn nrec args).
   { transitivity(map(fun x:term=>x)(skipn nrec args));[|apply map_id].
     apply map_ext_in. intros arg member.
     destruct(All_In _ _ _ member (All_skipn (n:=nrec) arguments))as[free].
     now apply nested_restore_marker_absent. }
   rw unchanged. eapply nested_inductive_arguments_conversion;[exact typed|].
   exact(nested_parameter_instance_conversion owner u Γ nrec args parameters T instance typed uniform).
 - cbn[nested_restore_marker].
   assert(different:ind<>marker).
   { intro same;subst ind. cbn in missing. rw eqb_refl in missing. discriminate. }
   destruct(eqb_specT ind marker);[contradiction|].
   eapply nested_inductive_arguments_conversion;[exact typed|].
   cbn in missing. apply andb_and in missing as [_ free]. apply forallb_All in free.
   clear typed foreign different n. revert free.
   induction fields as[|arg out args outputs child children ih];intro free;cbn;[constructor|].
   destruct(nested_all_uncons free)as[head tail]. constructor.
   + intros A typed. exact(restore _ _ _ _ child instance _ typed head).
   + now apply ih.
 - cbn in missing. apply andb_and in missing as[freeA freeB]. cbn[nested_restore_marker].
   pose proof(annotated_prod_decl typed)as dom_typed.
   pose proof(inversion_Prod_codom typed)as body_typed.
   pose proof(restore _ _ _ _ domain instance _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body (nested_parameter_instance_lift _ _ _ _ _ instance) _ body_typed freeB)as cB.
   assert(compared:convSpec0 typing Σ Γ (tProd na sa sb A B)
     (tProd na sa sb(nested_restore_marker marker owner parameters A')
       (nested_restore_marker marker owner(map(lift 1 0)parameters)B'))
     (tSort(Sort.sort_of_product sa sb))).
   { eapply conv_Prod;[reflexivity|apply eq_sort_refl| |apply eq_sort_refl| |exact dom_typed|exact cA|exact cB].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ body_typed). }
   exact(conversion_retype wfΣ compared typed).
 - cbn in missing. apply andb_and in missing as[freeA freeb]. cbn[nested_restore_marker].
   destruct(ComputationalSoundness.annotated_lambda_parts typed)as[dom_typed[cod_typed body_typed]].
   pose proof(restore _ _ _ _ domain instance _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body (nested_parameter_instance_lift _ _ _ _ _ instance) _ body_typed freeb)as cb.
   assert(compared:convSpec0 typing Σ Γ (tLambda na sa sb A B b)
     (tLambda na sa sb(nested_restore_marker marker owner parameters A')B
       (nested_restore_marker marker owner(map(lift 1 0)parameters)b'))(tProd na sa sb A B)).
   { eapply conv_Lambda;[reflexivity|apply eq_sort_refl| |apply eq_sort_refl| |exact dom_typed|exact cA| |exact cb].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ cod_typed).
     - now apply conv_Refl. }
   exact(conversion_retype wfΣ compared typed).
 - pose proof(positivity_reduction_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed)as next_typed.
   pose proof(nested_no_ind_occ_reduction wfΣ marker.(inductive_mind) fresh _ _ _ reduction missing)as next_missing.
   pose proof(restore _ _ _ _ rest instance _ next_typed next_missing)as compared.
   eapply conv_Trans;[exact(typing_closed_context typed)| |exact compared].
   exact(nested_head_reduction_comparison wfΣ hInj hHeads hNorm _ _ _ reduction _ typed).
 - cbn in missing. cbn[nested_restore_marker].
   destruct(PCUICConversionBoundary.inversion_tUp typed) as [A_typed [wf_target order]].
   pose proof(restore _ _ _ _ inner instance _ A_typed missing) as cA.
   assert(compared:convSpec0 typing Σ Γ (tUp s s' A)
     (tUp s s'(nested_restore_marker marker owner parameters A'))(tSort s')).
   { eapply conv_Up; first [exact(typing_wf_sort wfΣ A_typed)|exact wf_target
       |apply eq_sort_refl|exact order|exact cA]. }
   exact(conversion_retype wfΣ compared typed).
 - cbn in missing. cbn[nested_restore_marker].
   destruct(PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
     as (na0&sA0&sB0&A0&B0&s0&sT0&sU0&eT&f_typed&T_typed&concl&wf_target&order&up_typed).
   subst upT.
   pose proof(restore _ _ _ _ inner instance _ f_typed missing) as conv_f.
   assert(compared:convSpec0 typing Σ Γ (tUpA (tProd na0 sA0 sB0 A0 B0) ups upf)
     (tUpA (tProd na0 sA0 sB0 A0 B0) ups(nested_restore_marker marker owner parameters upf'))
     (arity_up (tProd na0 sA0 sB0 A0 B0) ups)).
   { eapply conv_UpA.
     - eapply type_UpA; try eassumption; exact (PCUICTyping.typing_tUpA_relevant typed).
     - eapply type_UpA; try eassumption; try exact (PCUICTyping.typing_tUpA_relevant typed). exact (conv_typing wfΣ _ _ _ _ conv_f).2.
     - apply conv_Refl. exact T_typed.
     - apply eq_sort_refl.
     - exact conv_f. }
   exact(conversion_retype wfΣ compared typed).
Qed.

Corollary nested_fresh_abstraction_restoration owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (instance:nested_parameter_instance owner u Γ parameters)
 (typed:typing Σ Γ source T):
 convSpec0 typing Σ Γ  source(nested_restore_marker marker owner parameters output)T.
Proof.
 eapply nested_abstraction_restoration;[exact fresh|exact abstraction|exact instance|exact typed|].
 eapply typing_undeclared_inductive_absent;eassumption.
Qed.
Corollary nested_fresh_abstraction_restoration_typing owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (instance:nested_parameter_instance owner u Γ parameters)
 (typed:typing Σ Γ source T):
 typing Σ Γ(nested_restore_marker marker owner parameters output)T.
Proof.
 eapply conv_typing;[exact wfΣ|].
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
 All2(fun a b=>∑ A,convSpec0 typing Σ Γ  a b A).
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
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ t output
| tanc_up parameters Γ s s' A A':
 nested_typed_nonproof Σ Γ(tUp s s' A) ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ(tUp s s' A)(tUp s s' A')
(* The arity lift twin of [tanc_up] (TO_REVIEW note 108). *)
| tanc_upA parameters Γ T s' f f':
 nested_typed_nonproof Σ Γ(tUpA T s' f) ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ f f' ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ(tUpA T s' f)(tUpA T s' f').
End Specification.
(** Non-proofness along the chain that reflects a Template reduct: below a
    root lift, across a positivity step and at the surface core. *)
Section NonproofChain.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ)(hHeads:DeclarativeNeutralInjectivity Σ)
 (hNorm:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ).
Lemma nested_up_body_nonproof Γ s s' A T : typing Σ Γ (tUp s s' A) T -> nested_typed_nonproof Σ Γ A.
Proof.
 intro typed. destruct (PCUICConversionBoundary.inversion_tUp typed) as [typedA _].
 exists (tSort s), (Sort.super s). split; [split; [exact typedA|]|].
 - apply type_Sort; [exact (typing_wf_local typedA)|exact (PCUICWfUniverses.typing_wf_sort wfΣ typedA)].
 - destruct s; cbn; discriminate.
Qed.
Lemma nested_upA_body_nonproof Γ T s' f X : typing Σ Γ (tUpA T s' f) X -> nested_typed_nonproof Σ Γ f.
Proof.
 intro typed. destruct (upA_body_typed_nonproof wfΣ hInj hHeads hNorm _ _ _ _ _ typed) as [sT body].
 exists T, sT. exact body.
Qed.
Lemma nested_step_nonproof Γ t u : positivity_step Σ Γ t u ->
 nested_typed_nonproof Σ Γ t -> nested_typed_nonproof Σ Γ u.
Proof.
 intros step [A [s [[typed sorted] nonproof]]]. exists A, s.
 split; [split; [|exact sorted]|exact nonproof].
 exact (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ typed).1.
Qed.
Lemma nested_core_nonproof Γ t : forall T, typing Σ Γ t T ->
 nested_typed_nonproof Σ Γ t -> nested_typed_nonproof Σ Γ (TemplateConversionSimulations.TemplateConversionReduction.source_surface_core t).
Proof.
 induction t; intros X typed nonproof; try exact nonproof; cbn [TemplateConversionSimulations.TemplateConversionReduction.source_surface_core].
 - match goal with IH : forall T, typing _ _ ?a T -> _ |- nested_typed_nonproof _ _ (TemplateConversionSimulations.TemplateConversionReduction.source_surface_core ?a) =>
     eapply IH end;
   [exact (PCUICConversionBoundary.inversion_tUp typed).1|exact (nested_up_body_nonproof _ _ _ _ _ typed)].
 - match goal with IH : forall T, typing _ _ ?a T -> _ |- nested_typed_nonproof _ _ (TemplateConversionSimulations.TemplateConversionReduction.source_surface_core ?a) =>
     eapply IH end;
   [exact (nested_typed_upA_body typed)|exact (nested_upA_body_nonproof _ _ _ _ _ typed)].
Qed.
End NonproofChain.
Section Restoration.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ).
(** The shared specification is independent of the environment induction's
    auxiliary typing predicate. Reflexive comparisons encode the same typing
    evidence as the concrete PCUIC nonproof witness. *)
Lemma nested_typed_nonproof_to_comparison Γ t:
 nested_typed_nonproof Σ Γ t -> nested_comparison_nonproof(convSpec0 typing)Σ Γ t.
Proof.
 intros[A[s[[typed sorted]nonproof]]]. exists A,s.
 split;[split;now apply conv_Refl|exact (box nonproof)].
Qed.
Lemma nested_comparison_nonproof_to_typed Γ t:
 nested_comparison_nonproof(convSpec0 typing)Σ Γ t -> nested_typed_nonproof Σ Γ t.
Proof.
 intros[A[s[[typed sorted]nonproof]]]. exists A,s.
 split;[split|exact (unbox nonproof)].
 - exact(conv_typing wfΣ _  _ _ _ typed).1.
 - exact(conv_typing wfΣ _  _ _ _ sorted).1.
Qed.
Theorem nested_typed_abstraction_to_common owner marker u nrec:
 forall parameters Γ source output,
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 comparison_abstract_nested_constructor(convSpec0 typing)Σ owner marker u nrec parameters Γ source output.
Proof.
 fix transport 5. intros parameters Γ source output abstracted.
 destruct abstracted as[parameters Γ t absent|
   parameters Γ args nonproof uniform absent|
   parameters Γ ind inst args outputs nonproof foreign children|
   parameters Γ na sa sb A B A' B' nonproof domain codomain|
   parameters Γ na sa sb A B b A' b' nonproof domain body|
   parameters Γ t next output nonproof reduced rest|
   parameters Γ s s' A A' nonproof inner |
   parameters Γ upT ups upf upf' nonproof inner].
 - now apply canc_closed.
 - apply canc_recursive;[now apply nested_typed_nonproof_to_comparison|exact uniform|exact absent].
 - apply canc_inductive;[now apply nested_typed_nonproof_to_comparison|exact foreign|].
   clear nonproof. revert args outputs children. fix pairs 3. intros xs ys children.
   destruct children;constructor;[eapply transport|eapply pairs];eassumption.
 - apply canc_product;[now apply nested_typed_nonproof_to_comparison|eapply transport|eapply transport];eassumption.
 - apply canc_lambda;[now apply nested_typed_nonproof_to_comparison|eapply transport|eapply transport];eassumption.
 - eapply canc_reduction;[now apply nested_typed_nonproof_to_comparison|exact reduced|eapply transport;exact rest].
 - apply canc_up;[now apply nested_typed_nonproof_to_comparison|eapply transport;exact inner].
 - apply canc_upA;[now apply nested_typed_nonproof_to_comparison|eapply transport;exact inner].
Qed.
Theorem nested_common_abstraction_to_typed owner marker u nrec:
 forall parameters Γ source output,
 comparison_abstract_nested_constructor(convSpec0 typing)Σ owner marker u nrec parameters Γ source output ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output.
Proof.
 fix transport 5. intros parameters Γ source output abstracted.
 destruct abstracted as[parameters Γ t absent|
   parameters Γ args nonproof uniform absent|
   parameters Γ ind inst args outputs nonproof foreign children|
   parameters Γ na sa sb A B A' B' nonproof domain codomain|
   parameters Γ na sa sb A B b A' b' nonproof domain body|
   parameters Γ t next output nonproof reduced rest|
   parameters Γ s s' A A' nonproof inner |
   parameters Γ upT ups upf upf' nonproof inner].
 - now apply tanc_closed.
 - apply tanc_recursive;[now apply nested_comparison_nonproof_to_typed|exact uniform|exact absent].
 - apply tanc_inductive;[now apply nested_comparison_nonproof_to_typed|exact foreign|].
   clear nonproof. revert args outputs children. fix pairs 3. intros xs ys children.
   destruct children;constructor;[eapply transport|eapply pairs];eassumption.
 - apply tanc_product;[now apply nested_comparison_nonproof_to_typed|eapply transport|eapply transport];eassumption.
 - apply tanc_lambda;[now apply nested_comparison_nonproof_to_typed|eapply transport|eapply transport];eassumption.
 - eapply tanc_reduction;[now apply nested_comparison_nonproof_to_typed|exact reduced|eapply transport;exact rest].
 - apply tanc_up;[now apply nested_comparison_nonproof_to_typed|eapply transport;exact inner].
 - apply tanc_upA;[now apply nested_comparison_nonproof_to_typed|eapply transport;exact inner].
Qed.
Lemma nested_typed_uniform_arguments_conversion Γ nrec args parameters
 (uniform:nested_typed_uniform_parameters Σ Γ(firstn nrec args)parameters):
 All2(fun a b=>forall A,typing Σ Γ a A->convSpec0 typing Σ Γ  a b A)
 args(parameters++skipn nrec args).
Proof.
 assert(prefix:All2(fun a b=>forall A,typing Σ Γ a A->convSpec0 typing Σ Γ  a b A)
   (firstn nrec args)parameters).
 { eapply All2_impl;[exact uniform|]. intros a b[T converted]A typed.
   exact(conversion_retype wfΣ converted typed). }
 assert(tail:All2(fun a b=>forall A,typing Σ Γ a A->convSpec0 typing Σ Γ  a b A)
   (skipn nrec args)(skipn nrec args)).
 { apply All2_refl. intros a A typed. now apply conv_Refl. }
 pose proof(All2_app _ _ _ _ _ _ _ prefix tail)as compared.
 now rw firstn_skipn in compared.
Qed.
Theorem nested_typed_abstraction_restoration owner marker u nrec
 (fresh:lookup_env Σ marker.(inductive_mind)=None):
 forall parameters Γ source output,
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall T,typing Σ Γ source T -> no_ind_occ marker.(inductive_mind)source ->
 convSpec0 typing Σ Γ  source(nested_restore_marker marker owner parameters output)T.
Proof.
 fix restore 5. intros parameters Γ source output abstraction T typed missing.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args nonproof uniform absent
 |parameters Γ ind inst args outputs nonproof foreign fields
 |parameters Γ na sa sb A B A' B' nonproof domain body
 |parameters Γ na sa sb A B b A' b' nonproof domain body
 |parameters Γ t next output nonproof reduction rest
 |parameters Γ s s' A A' nonproof inner |
 parameters Γ upT ups upf upf' nonproof inner].
 - rw (nested_restore_marker_absent marker owner t parameters missing). now apply conv_Refl.
 - cbn[nested_restore_marker]. rw eqb_refl.
   assert(arguments:All(no_ind_occ marker.(inductive_mind))args).
   { cbn in missing. apply andb_and in missing as [_ free]. now apply forallb_All. }
   assert(unchanged:map(nested_restore_marker marker owner parameters)(skipn nrec args)=skipn nrec args).
   { transitivity(map(fun x:term=>x)(skipn nrec args));[|apply map_id].
     apply map_ext_in. intros arg member.
     destruct(All_In _ _ _ member (All_skipn (n:=nrec) arguments))as[free].
     now apply nested_restore_marker_absent. }
   rw unchanged. eapply(nested_inductive_arguments_conversion wfΣ hInj hHeads hNorm hComparison);[exact typed|].
   now apply nested_typed_uniform_arguments_conversion.
 - cbn[nested_restore_marker].
   assert(different:ind<>marker).
   { intro same;subst ind. cbn in missing. rw eqb_refl in missing. discriminate. }
   destruct(eqb_specT ind marker);[contradiction|].
   eapply(nested_inductive_arguments_conversion wfΣ hInj hHeads hNorm hComparison);[exact typed|].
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
   assert(compared:convSpec0 typing Σ Γ (tProd na sa sb A B)
     (tProd na sa sb(nested_restore_marker marker owner parameters A')
       (nested_restore_marker marker owner(map(lift 1 0)parameters)B'))
     (tSort(Sort.sort_of_product sa sb))).
   { eapply conv_Prod;[reflexivity|apply eq_sort_refl| |apply eq_sort_refl| |exact dom_typed|exact cA|exact cB].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ body_typed). }
   exact(conversion_retype wfΣ compared typed).
 - cbn in missing. apply andb_and in missing as[freeA freeb]. cbn[nested_restore_marker].
   destruct(ComputationalSoundness.annotated_lambda_parts typed)as[dom_typed[cod_typed body_typed]].
   pose proof(restore _ _ _ _ domain _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body _ body_typed freeb)as cb.
   assert(compared:convSpec0 typing Σ Γ (tLambda na sa sb A B b)
     (tLambda na sa sb(nested_restore_marker marker owner parameters A')B
       (nested_restore_marker marker owner(map(lift 1 0)parameters)b'))(tProd na sa sb A B)).
   { eapply conv_Lambda;[reflexivity|apply eq_sort_refl| |apply eq_sort_refl| |exact dom_typed|exact cA| |exact cb].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ cod_typed).
     - now apply conv_Refl. }
   exact(conversion_retype wfΣ compared typed).
 - pose proof(positivity_reduction_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed)as next_typed.
   pose proof(nested_no_ind_occ_reduction wfΣ marker.(inductive_mind) fresh _ _ _ reduction missing)as next_missing.
   pose proof(restore _ _ _ _ rest _ next_typed next_missing)as compared.
   eapply conv_Trans;[exact(typing_closed_context typed)| |exact compared].
   exact(nested_head_reduction_comparison wfΣ hInj hHeads hNorm _ _ _ reduction _ typed).
 - cbn in missing. cbn[nested_restore_marker].
   destruct(PCUICConversionBoundary.inversion_tUp typed) as [A_typed [wf_target order]].
   pose proof(restore _ _ _ _ inner _ A_typed missing) as cA.
   assert(compared:convSpec0 typing Σ Γ (tUp s s' A)
     (tUp s s'(nested_restore_marker marker owner parameters A'))(tSort s')).
   { eapply conv_Up; first [exact(typing_wf_sort wfΣ A_typed)|exact wf_target
       |apply eq_sort_refl|exact order|exact cA]. }
   exact(conversion_retype wfΣ compared typed).
 - cbn in missing. cbn[nested_restore_marker].
   destruct(PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
     as (na0&sA0&sB0&A0&B0&s0&sT0&sU0&eT&f_typed&T_typed&concl&wf_target&order&up_typed).
   subst upT.
   pose proof(restore _ _ _ _ inner _ f_typed missing) as conv_f.
   assert(compared:convSpec0 typing Σ Γ (tUpA (tProd na0 sA0 sB0 A0 B0) ups upf)
     (tUpA (tProd na0 sA0 sB0 A0 B0) ups(nested_restore_marker marker owner parameters upf'))
     (arity_up (tProd na0 sA0 sB0 A0 B0) ups)).
   { eapply conv_UpA.
     - eapply type_UpA; try eassumption; exact (PCUICTyping.typing_tUpA_relevant typed).
     - eapply type_UpA; try eassumption; try exact (PCUICTyping.typing_tUpA_relevant typed). exact (conv_typing wfΣ _ _ _ _ conv_f).2.
     - apply conv_Refl. exact T_typed.
     - apply eq_sort_refl.
     - exact conv_f. }
   exact(conversion_retype wfΣ compared typed).
Qed.

Corollary nested_fresh_typed_abstraction_restoration owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (typed:typing Σ Γ source T):
 convSpec0 typing Σ Γ  source(nested_restore_marker marker owner parameters output)T.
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
 eapply conv_typing;[exact wfΣ|].
 eapply nested_fresh_typed_abstraction_restoration;eassumption.
Qed.
End Restoration.

Import PCUICNormalCertificate PCUICNormalComplete.
Section ProofOpacity.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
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
 (abstracted:comparison_abstract_nested_constructor(convSpec0 typing)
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
 constructor;[|constructor]. exists P. apply conv_PI;[exact typed_p|exact typed_q|].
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
Lemma nested_All2_map_erasure {A}(f g:A->term) l:
 All(fun x=>lift_erasure(f x)(g x))l -> All2 lift_erasure(map f l)(map g l).
Proof. induction 1;constructor;auto. Qed.
Ltac re_child := match goal with
 | ih:forall (values:list term)(k:nat)(parameters:list term), _ |- lift_erasure _ _ => eapply ih end.
Ltac re_list := apply nested_All2_map_erasure;eapply All_impl;[eassumption|];cbn;
 let ih:=fresh "ih" in intros ? ih;eapply ih.
Lemma nested_All2_branch_erasure {A}(f g:A->branch term) l:
 All(fun x=>(erased_context(bcontext(f x))=erased_context(bcontext(g x)))×lift_erasure(bbody(f x))(bbody(g x)))l ->
 All2(fun b b':branch term=>(erased_context(bcontext b)=erased_context(bcontext b'))×lift_erasure(bbody b)(bbody b'))
  (map f l)(map g l).
Proof. induction 1;constructor;auto. Qed.
Ltac br_list := apply nested_All2_branch_erasure;eapply All_impl;[eassumption|];cbn;
 let ih:=fresh "ih" in intros ? [_ ih];unfold map_branch_k;cbn[id bcontext bbody];split;[reflexivity|];
 rw ?nested_restore_prefix_lifts ?Nat.add_assoc;eapply ih.
Lemma nested_All2_def_erasure {A}(f g:A->def sort term) l:
 All(fun x=>(dname(f x)=dname(g x))×(lift_erasure(dtype(f x))(dtype(g x))×(lift_erasure(dbody(f x))(dbody(g x))×(rarg(f x)=rarg(g x)))))l ->
 All2(fun d d':def sort term=>(dname d=dname d')×(lift_erasure(dtype d)(dtype d')×(lift_erasure(dbody d)(dbody d')×(rarg d=rarg d'))))
  (map f l)(map g l).
Proof. induction 1;constructor;auto. Qed.
Ltac def_list := apply nested_All2_def_erasure;eapply All_impl;[eassumption|];cbn;
 let ih:=fresh "ih" in let ih':=fresh "ih" in intros ? [ih ih'];
 split;[reflexivity|split;[eapply ih|split;[eapply ih'|reflexivity]]].
Lemma nested_prefix_subst_erasure σ n k P:
 n=#|σ| -> All2 lift_erasure(map(lift0 k)P)(map(fun x=>subst σ k(lift0(k+n)x))P).
Proof.
 intros ->. induction P;cbn;constructor;auto.
 replace(subst σ k(lift0(k+#|σ|)a))with(lift0 k a);[apply lift_erasure_refl|].
 replace(k+#|σ|)with(#|σ|+k)by lia. symmetry. apply simpl_subst_rec;lia.
Qed.
Lemma nested_restore_skeleton_substitution marker owner t values k parameters:
 annotation_skeleton(nested_restore_marker marker owner(map(lift0 k)parameters)(subst values k t))=
 annotation_skeleton(subst(map(nested_restore_marker marker owner parameters)values)k
  (nested_restore_marker marker owner(map(lift0(k+#|values|))parameters)t)).
Proof. rw annotation_skeleton_subst nested_restore_marker_computational_substitution map_map. reflexivity. Qed.
(** Restoration keeps the arity signature, so substituting restored values
    keeps the shape of a stored arity (the arity of an arity lift is kept
    as an annotation, TO_REVIEW.md, 108). *)
Lemma nested_restore_marker_arity_sig marker owner t : forall parameters,
 arity_sig(nested_restore_marker marker owner parameters t)=arity_sig t.
Proof.
 induction t;intro parameters;cbn[nested_restore_marker arity_sig];try reflexivity.
 all: first[apply IHt|apply(f_equal sg_prod);apply IHt2
   |match goal with |- context[eq_inductive ?a ?b] => destruct(eq_inductive a b) end;reflexivity].
Qed.
Lemma nested_restore_values_shape marker owner parameters values :
 All2 arity_shape values(map(nested_restore_marker marker owner parameters)values).
Proof.
 induction values;cbn;constructor;[|assumption].
 exact(eq_sym(nested_restore_marker_arity_sig _ _ _ _)).
Qed.
Lemma arity_shape_subst_pointwise σ σ' m T T' :
 All2 arity_shape σ σ' -> arity_shape T T' -> arity_shape(subst σ m T)(subst σ' m T').
Proof.
 intros hσ h. unfold arity_shape in h |- *.
 rw (arity_sig_subst σ m T). rw (arity_sig_subst σ' m T'). rw h.
 apply sig_inst_ext. intros m0 k. unfold subst_sig. cbn.
 destruct(Nat.leb m0 k);[|reflexivity].
 destruct(nth_error σ(k-m0))eqn:hn.
 + destruct(All2_nth_error_Some _ _ hσ hn)as[t'[hn' ht]]. rw hn'.
   exact(arity_shape_lift _ _ _ _ ht).
 + rw (All2_nth_error_None _ hσ hn). rw (All2_length hσ). reflexivity.
Qed.
Lemma nested_restore_marker_substitution_erasure marker owner t:
 forall values k parameters,
 lift_erasure(nested_restore_marker marker owner(map(lift k 0)parameters)(subst values k t))
  (subst(map(nested_restore_marker marker owner parameters)values)k
    (nested_restore_marker marker owner(map(lift(k+#|values|)0)parameters)t)).
Proof.
 induction t using term_forall_list_ind;intros values k parameters;cbn;
 rw ?map_map ?length_map ?nested_restore_prefix_lifts_comp ?nested_restore_prefix_lifts.
 1:{ destruct(leb k n);cbn;[|constructor]. rw nth_error_map.
   destruct(nth_error values(n-k))as[value|]eqn:selected;cbn;[|rw ?length_map;constructor].
   change(lift0 k value)with(lift k 0 value). rw nested_restore_marker_lift. apply lift_erasure_refl. }
 all: try (match goal with |- lift_erasure(if eq_inductive ?i ?m then _ else _)_=>destruct(eq_inductive i m)end;
   cbn;rw ?map_app ?map_map;constructor;try apply All2_app;try (apply nested_prefix_subst_erasure;now rw length_map);re_list).
 all: try (apply le_prim;apply(nested_restore_skeleton_substitution _ _(tPrim _))).
 all: try match goal with h:tCasePredProp _ _ _ |- _ => destruct h as [? [? [_ ?]]] end.
 all: try (apply le_up;re_child).
 all: try (apply le_upA;[apply arity_shape_subst_pointwise;[apply nested_restore_values_shape|apply arity_shape_refl]|re_child]).
 all: try solve[constructor].
 all: try (constructor;cbn;
   repeat first[reflexivity|re_child|re_list|br_list|def_list|apply All2_app|progress rw map_map|progress rw !Nat.add_assoc]).
Qed.

Lemma nested_restore_marker_beta_erasure marker owner parameters body value:
 lift_erasure(nested_restore_marker marker owner parameters(subst0[value]body))
  (subst0[nested_restore_marker marker owner parameters value]
   (nested_restore_marker marker owner(map(lift 1 0)parameters)body)).
Proof.
 pose proof(nested_restore_marker_substitution_erasure marker owner body [value] 0 parameters)as same.
 rw map_lift0 in same. exact same.
Qed.

Section Simulation.
Context {cf:checker_flags}(Σ:global_env_ext)(marker owner:inductive)(parameters:list term).
Lemma nested_restored_beta_step Γ na sa sb A B na' sa' sb' A' B' body value:
 ∑ next (st:positivity_step Σ Γ
   (nested_restore_marker marker owner parameters
    (tApp na sa sb A B(tLambda na' sa' sb' A' B' body)value))next),(positivity_drop st=false) *
   (lift_erasure(nested_restore_marker marker owner parameters(subst0[value]body))next).
Proof.
 exists(subst0[nested_restore_marker marker owner parameters value]
   (nested_restore_marker marker owner(map(lift 1 0)parameters)body)).
 simple refine(_;(_,_));[apply pos_beta|reflexivity|apply nested_restore_marker_beta_erasure].
Qed.
Lemma nested_restored_zeta_step Γ na s value A body B:
 ∑ next (st:positivity_step Σ Γ
   (nested_restore_marker marker owner parameters(tLetIn na s value A body B))next),(positivity_drop st=false) *
   (lift_erasure(nested_restore_marker marker owner parameters(subst0[value]body))next).
Proof.
 exists(subst0[nested_restore_marker marker owner parameters value]
   (nested_restore_marker marker owner(map(lift 1 0)parameters)body)).
 simple refine(_;(_,_));[apply pos_zeta|reflexivity|apply nested_restore_marker_beta_erasure].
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
Proof. apply pos_proj. now rw nth_error_map selected. Defined.
Lemma nested_restored_application_step Γ na sa sb A B f f' arg reduced
 (not_fix:fix_spine f=false)
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters f)reduced)
 (same:lift_erasure(nested_restore_marker marker owner parameters f')reduced):
 ∑ next (st:positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tApp na sa sb A B f arg))next),(positivity_drop st=positivity_drop step) *
  (lift_erasure(nested_restore_marker marker owner parameters(tApp na sa sb A B f' arg))next).
Proof.
 exists(tApp na sa sb A B reduced(nested_restore_marker marker owner parameters arg)). simple refine(_;(_,_)).
 - apply pos_step_app;[now rw nested_restore_marker_fix_spine|exact step].
 - reflexivity.
 - cbn. constructor;[exact same|apply lift_erasure_refl].
Qed.
Lemma nested_restored_case_step Γ ci p c c' branches reduced mdecl idecl
 (declared:lookup_inductive Σ ci.(ci_ind)=Some(mdecl,idecl))
 (relevant:idecl.(ind_relevance)=Relevant)
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters c)reduced)
 (same:lift_erasure(nested_restore_marker marker owner parameters c')reduced):
 ∑ next (st:positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tCase ci p c branches))next),(positivity_drop st=positivity_drop step) *
  (lift_erasure(nested_restore_marker marker owner parameters(tCase ci p c' branches))next).
Proof.
 cbn[nested_restore_marker]. eexists. simple refine(_;(_,_));[eapply pos_step_case;eassumption|reflexivity|]. cbn. apply le_case;cbn;try reflexivity;try exact same;try apply lift_erasure_refl;
  apply All2_refl;intros;try split;try reflexivity;apply lift_erasure_refl.
Qed.
Lemma nested_restored_projection_congruence Γ p u pars s c c' reduced
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters c)reduced)
 (same:lift_erasure(nested_restore_marker marker owner parameters c')reduced):
 ∑ next (st:positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tProj p u pars s c))next),(positivity_drop st=positivity_drop step) *
  (lift_erasure(nested_restore_marker marker owner parameters(tProj p u pars s c'))next).
Proof.
 cbn[nested_restore_marker]. eexists. simple refine(_;(_,_));[now apply pos_step_proj|reflexivity|]. cbn. constructor. exact same.
Qed.
Context {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}(wfΣ:wf Σ)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Lemma nested_restored_delta_step Γ name u declaration body
 (declared:declared_constant Σ name declaration)(value:declaration.(cst_body)=Some body)
 (closed:closed body):
 ∑ st:positivity_step Σ Γ(nested_restore_marker marker owner parameters(tConst name u))
   (nested_restore_marker marker owner parameters(subst_instance u body)),positivity_drop st=false.
Proof.
 rw (nested_restore_marker_absent marker owner (subst_instance u body) parameters).
 - rw no_ind_occ_subst_instance. eapply declared_constant_body_fresh_absent;
     [exact wfΣ| |exact declared|exact value]. now apply fresh_global_iff_lookup_global_None.
 - simple refine(_;_);[apply pos_delta with(decl:=declaration);try assumption|reflexivity].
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
   (lift_erasure(nested_restore_marker marker owner parameters body)restored).
Proof.
 unfold unfold_fix in unfolds |- *. unfold nested_restored_definitions at 1. rw nth_error_map.
 destruct(nth_error defs idx)as[d|];[|discriminate]. injection unfolds as <- <-. cbn.
 eexists. split;[reflexivity|].
 pose proof(nested_restore_marker_substitution_erasure marker owner d.(dbody)(fix_subst defs)0 parameters)as same.
 rw map_lift0 fix_subst_length nested_restore_fix_subst in same. exact same.
Qed.
Lemma nested_restored_unfold_cofix marker owner parameters defs idx narg body
 (unfolds:unfold_cofix defs idx=Some(narg,body)):
 ∑ restored,(unfold_cofix(nested_restored_definitions marker owner parameters defs)idx=Some(narg,restored)) *
   (lift_erasure(nested_restore_marker marker owner parameters body)restored).
Proof.
 unfold unfold_cofix in unfolds |- *. unfold nested_restored_definitions at 1. rw nth_error_map.
 destruct(nth_error defs idx)as[d|];[|discriminate]. injection unfolds as <- <-. cbn.
 eexists. split;[reflexivity|].
 pose proof(nested_restore_marker_substitution_erasure marker owner d.(dbody)(cofix_subst defs)0 parameters)as same.
 rw map_lift0 cofix_subst_length nested_restore_cofix_subst in same. exact same.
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
 all: first [ apply IHt | solve [destruct n; cbn; [trivial|apply IHt2]] | apply IHt3 | apply IHt2 ].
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
 ∑ next (st:positivity_step Σ Γ(nested_restore_marker marker owner parameters(mkApps(tFix defs idx)args))next),(positivity_drop st=false) *
 (lift_erasure(nested_restore_marker marker owner parameters(mkApps fn args))next).
Proof.
 destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds)as[restored[unfolded same]].
 rw !nested_restore_marker_mkApps.
 exists(mkApps restored(map(nested_restored_annot marker owner parameters)args)). simple refine(_;(_,_)).
 - eapply pos_fix.
   + now apply nested_restored_fix_relevance.
   + exact unfolded.
   + rw map_map. change(is_constructor narg(map(fun a=>nested_restore_marker marker owner parameters a.(aa_arg))args)=true).
     rw -(map_map aa_arg(nested_restore_marker marker owner parameters)args).
     now apply nested_restored_constructor_argument.
 - reflexivity.
 - apply lift_erasure_mkApps;[exact same|apply All2_refl;intro;apply lift_erasure_refl].
Qed.
Lemma nested_restored_cofix_projection Γ p u pars s defs idx args narg fn
 (unfolds:unfold_cofix defs idx=Some(narg,fn)):
 ∑ next (st:positivity_step Σ Γ
 (nested_restore_marker marker owner parameters(tProj p u pars s(mkApps(tCoFix defs idx)args)))next),(positivity_drop st=false) *
 (lift_erasure(nested_restore_marker marker owner parameters(tProj p u pars s(mkApps fn args)))next).
Proof.
 destruct(nested_restored_unfold_cofix marker owner parameters _ _ _ _ unfolds)as[restored[unfolded same]].
 cbn[nested_restore_marker]. rw !nested_restore_marker_mkApps.
 exists(tProj p u pars s(mkApps restored(map(nested_restored_annot marker owner parameters)args))). simple refine(_;(_,_)).
 - now apply pos_cofix_proj with(narg:=narg).
 - reflexivity.
 - constructor.
   apply lift_erasure_mkApps;[exact same|apply All2_refl;intro;apply lift_erasure_refl].
Qed.
End RecursiveSimulation.

Section RestoredValues.
Context (marker owner:inductive)(parameters:list term).
Lemma nested_restore_upA_shape T s' x:
 ∑ T' r', nested_restore_marker marker owner parameters(tUpA T s' x)=tUpA T' r'(nested_restore_marker marker owner parameters x).
Proof. do 2 eexists. reflexivity. Qed.
Lemma nested_restore_lambda_shape na sA sB A B b:
 ∑ na' sA' sB' A' B' b', nested_restore_marker marker owner parameters(tLambda na sA sB A B b)=tLambda na' sA' sB' A' B' b'.
Proof. do 6 eexists. reflexivity. Qed.
Lemma nested_restore_fix_shape mfix idx args d: nth_error mfix idx=Some d ->
 ∑ mfix' args' d',(nested_restore_marker marker owner parameters(mkApps(tFix mfix idx)args)=mkApps(tFix mfix' idx)args') *
   ((nth_error mfix' idx=Some d') * ((d'.(rarg)=d.(rarg)) * (#|args'|=#|args|))).
Proof.
 intro nth. rw nested_restore_marker_mkApps. cbn[nested_restore_marker].
 eexists _,_,_. split;[reflexivity|]. split;[rw nth_error_map nth;reflexivity|].
 split;[reflexivity|now rw length_map].
Qed.
Lemma nested_restore_cofix_shape mfix idx args:
 ∑ mfix' args', nested_restore_marker marker owner parameters(mkApps(tCoFix mfix idx)args)=mkApps(tCoFix mfix' idx)args'.
Proof. rw nested_restore_marker_mkApps. cbn[nested_restore_marker]. do 2 eexists. reflexivity. Qed.
Lemma nested_restore_construct_shape ind k u args:
 ∑ ind' u' args', nested_restore_marker marker owner parameters(tConstruct ind k u args)=tConstruct ind' k u' args'.
Proof. do 3 eexists. reflexivity. Qed.
Lemma nested_restore_pos_lift_value t:
 pos_lift_value t=true -> pos_lift_value(nested_restore_marker marker owner parameters t)=true.
Proof.
 exact(value_map_lift _ nested_restore_upA_shape nested_restore_lambda_shape
   nested_restore_fix_shape nested_restore_cofix_shape nested_restore_construct_shape t).
Qed.
Lemma nested_restore_pos_cofix_value t:
 pos_cofix_value t=true -> pos_cofix_value(nested_restore_marker marker owner parameters t)=true.
Proof.
 exact(value_map_cofix _ nested_restore_upA_shape nested_restore_lambda_shape
   nested_restore_fix_shape nested_restore_cofix_shape nested_restore_construct_shape t).
Qed.
Lemma nested_restore_pos_elim_value t:
 pos_elim_value t=true -> pos_elim_value(nested_restore_marker marker owner parameters t)=true.
Proof.
 exact(value_map_elim _ nested_restore_upA_shape nested_restore_lambda_shape
   nested_restore_fix_shape nested_restore_cofix_shape nested_restore_construct_shape t).
Qed.
Lemma nested_restore_pos_drop_value t:
 pos_lift_value t || pos_cofix_value t=true ->
 pos_lift_value(nested_restore_marker marker owner parameters t) ||
 pos_cofix_value(nested_restore_marker marker owner parameters t)=true.
Proof.
 exact(value_map_drop _ nested_restore_upA_shape nested_restore_lambda_shape
   nested_restore_fix_shape nested_restore_cofix_shape nested_restore_construct_shape t).
Qed.
Lemma nested_restore_marker_up_at X s' x:
 nested_restore_marker marker owner parameters(up_at X s' x)=
 up_at X s'(nested_restore_marker marker owner parameters x).
Proof. destruct X;reflexivity. Qed.
End RestoredValues.

Section FixArgument.
Context {cf:checker_flags}(Σ:global_env_ext)(marker owner:inductive)(parameters:list term).
Lemma nested_restored_fix_argument Γ defs idx pre a suffix value reduced narg fn
 (relevant:fix_recursive_relevance defs idx=Some Relevant)
 (unfolds:unfold_fix defs idx=Some(narg,fn))(position:#|pre|=narg)
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters a.(aa_arg))reduced)
 (same:lift_erasure(nested_restore_marker marker owner parameters value)reduced):
 ∑ next (st:positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(mkApps(tFix defs idx)(pre++a::suffix)))next),(positivity_drop st=positivity_drop step) *
  (lift_erasure(nested_restore_marker marker owner parameters
    (mkApps(tFix defs idx)(pre++mk_app_annot a.(aa_name)a.(aa_sdom)a.(aa_scod)a.(aa_dom)a.(aa_cod)value::suffix)))next).
Proof.
 destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds)as[restored[unfolded matches]].
 rw !nested_restore_marker_mkApps !map_app. cbn[map].
 exists(mkApps(tFix(nested_restored_definitions marker owner parameters defs)idx)
   (map(nested_restored_annot marker owner parameters)pre++
    mk_app_annot a.(aa_name)a.(aa_sdom)a.(aa_scod)a.(aa_dom)a.(aa_cod)reduced::
    map(nested_restored_annot marker owner parameters)suffix)). simple refine(_;(_,_)).
 - apply pos_fix_arg with(narg:=narg)(fn:=restored)(a:=nested_restored_annot marker owner parameters a).
   + now apply nested_restored_fix_relevance.
   + exact unfolded.
   + now rw length_map.
   + exact step.
 - reflexivity.
 -    apply lift_erasure_mkApps;[apply lift_erasure_refl|]. apply All2_app;[apply All2_refl;intro;apply lift_erasure_refl|].
   constructor;[exact same|apply All2_refl;intro;apply lift_erasure_refl].
Qed.
End FixArgument.

(** Proof-only classification: contraction of a constructor case is the
    remaining simulation rule. Congruences recursively inherit this condition. *)
Section SupportedSteps.
Context {cf:checker_flags}(Σ:global_env_ext).
Fixpoint nested_step_without_iota Γ t u(step:positivity_step Σ Γ t u){struct step}:Prop.
Proof.
 destruct step;[exact True|exact True|exact True|exact False|..];
 first[match goal with child:positivity_step _ _ _ _ |- _=>exact(nested_step_without_iota _ _ _ child)end|exact True].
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
 ∑ actual (st:positivity_step Σ Γ(nested_restore_marker marker owner parameters source)actual),
  (positivity_drop st=positivity_drop reduced) *
  (lift_erasure(nested_restore_marker marker owner parameters target)actual).
Proof.
 induction reduced;cbn[nested_step_without_iota];intro compatible.
 - apply nested_restored_beta_step.
 - apply nested_restored_zeta_step.
 - destruct(nested_restored_delta_step Σ marker owner parameters wfΣ fresh Γ c u decl body ltac:(now apply declared_constant_from_gen) e0 i)as[st dropped].
   exists _,st. split;[exact dropped|apply lift_erasure_refl].
 - contradiction.
 - eapply nested_restored_cofix_projection;eassumption.
 - eexists. simple refine(_;(_,_));[eapply nested_restored_projection_step;eassumption|reflexivity|apply lift_erasure_refl].
 - eapply nested_restored_fix_step;eassumption.
 - destruct(IHreduced compatible)as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped.
   eapply nested_restored_fix_argument;eassumption.
 - eexists. simple refine(_;(_,_));[cbn[nested_restore_marker];apply pos_up_app|reflexivity|apply lift_erasure_refl].
 - eexists. simple refine(_;(_,_));[cbn[nested_restore_marker];eapply pos_up_case;eassumption|reflexivity|apply lift_erasure_refl].
 - eexists. simple refine(_;(_,_));[cbn[nested_restore_marker];apply pos_up_proj|reflexivity|apply lift_erasure_refl].
 - match goal with unfolds:unfold_fix _ _=Some(?n,_), lifted:aa_arg _=tUp ?s ?s' ?x |- _ =>
     rename unfolds into unfolds0; rename lifted into lifted0 end.
   destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds0)as[restored[unfolded matches]].
   rw !nested_restore_marker_mkApps !map_app. cbn[map].
   eexists. simple refine(_;(_,_)).
   + eapply pos_up_fix_arg;[now apply nested_restored_fix_relevance|exact unfolded|now rw length_map|].
     unfold nested_restored_annot;cbn. rw lifted0. reflexivity.
   + reflexivity.
   + unfold nested_restored_annot;cbn. apply lift_erasure_refl.
 - destruct(IHreduced compatible)as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped.
   eapply nested_restored_application_step;eassumption.
 - destruct(IHreduced compatible)as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped.
   eapply nested_restored_case_step;eassumption.
 - destruct(IHreduced compatible)as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped.
   eapply nested_restored_projection_congruence;eassumption.
 - destruct(IHreduced compatible)as[actual[step[dropped same]]]. eexists. simple refine(_;(_,_)).
   + cbn[nested_restore_marker]. apply pos_step_upA. exact step.
   + cbn[positivity_drop]. exact dropped.
   + cbn[nested_restore_marker]. apply le_upA;[apply arity_shape_refl|exact same].
 - cbn[nested_restore_marker]. eexists. simple refine(_;(_,_)).
   + eapply pos_upA_beta;[eassumption|eassumption|apply nested_restore_pos_lift_value;eassumption].
   + reflexivity.
   + rw nested_restore_marker_up_at. cbn[nested_restore_marker]. unfold subst1. eapply lift_erasure_up_at.
     * apply subst_arity_concl;eassumption.
     * apply subst_arity_concl;eassumption.
     * apply arity_shape_subst_pointwise;[exact(nested_restore_values_shape marker owner parameters [_])|apply arity_shape_refl].
     * apply lift_erasure_refl.
 - cbn[nested_restore_marker]. eexists. simple refine(_;(_,_));
   [apply pos_upA_app;[eassumption|apply nested_restore_pos_drop_value;eassumption]|reflexivity|apply lift_erasure_refl].
 - eexists. simple refine(_;(_,_));
   [cbn[nested_restore_marker];eapply pos_upA_case;[eassumption|eassumption|apply nested_restore_pos_elim_value;eassumption]
   |reflexivity|apply lift_erasure_refl].
 - eexists. simple refine(_;(_,_));
   [cbn[nested_restore_marker];apply pos_upA_proj;apply nested_restore_pos_elim_value;eassumption
   |reflexivity|apply lift_erasure_refl].
 - match goal with unfolds:unfold_fix _ _=Some(?n,_), lifted:aa_arg _=tUpA _ _ _ |- _ =>
     rename unfolds into unfolds0; rename lifted into lifted0 end.
   destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds0)as[restored[unfolded matches]].
   rw !nested_restore_marker_mkApps !map_app. cbn[map].
   eexists. simple refine(_;(_,_)).
   + eapply pos_upA_fix_arg;[now apply nested_restored_fix_relevance|exact unfolded|now rw length_map| |].
     * unfold nested_restored_annot;cbn. rw lifted0. reflexivity.
     * apply nested_restore_pos_elim_value;eassumption.
   + reflexivity.
   + unfold nested_restored_annot;cbn. apply lift_erasure_refl.
 - cbn[nested_restore_marker]. eexists. simple refine(_;(_,_));[apply pos_upA_up|reflexivity|apply lift_erasure_refl].
 - cbn[nested_restore_marker]. eexists. simple refine(_;(_,_)).
   + eapply pos_upA_cofix;[eassumption|eassumption|apply nested_restore_pos_cofix_value;eassumption].
   + reflexivity.
   + rw nested_restore_marker_up_at. cbn[nested_restore_marker]. unfold subst1. eapply lift_erasure_up_at.
     * apply subst_arity_concl;eassumption.
     * apply subst_arity_concl;eassumption.
     * apply arity_shape_subst_pointwise;[exact(nested_restore_values_shape marker owner parameters [_])|apply arity_shape_refl].
     * apply lift_erasure_refl.
Qed.
Theorem nested_restoration_non_iota_reduction_erasure Γ source target
 (reduced:positivity_reduction Σ Γ source target):
 nested_reduction_without_iota Σ _ _ _ reduced ->
 ∑ actual,positivity_reduction Σ Γ(nested_restore_marker marker owner parameters source)actual *
  lift_erasure(nested_restore_marker marker owner parameters target)actual.
Proof.
 induction reduced as[t|t u v first rest ih];intro compatible.
 - eexists. split;[apply pos_red_refl|apply lift_erasure_refl].
 - destruct compatible as[head tail].
   destruct(nested_restoration_non_iota_step _ _ _ first head)as[actual[step[_ same]]].
   destruct(ih tail)as[endpoint[chain target_same]].
   destruct(lift_erasure_reduction_simulation Σ Γ Γ _ _ _ chain same)
     as[endpoint'[followed alignment]].
   exists endpoint'. split;[eapply pos_red_step;eassumption|].
   exact(lift_erasure_trans _ _ _ target_same alignment).
Qed.
Theorem nested_restoration_non_iota_reduction Γ source target
 (reduced:positivity_reduction Σ Γ source target):
 nested_reduction_without_iota Σ _ _ _ reduced ->
 ∑ actual,positivity_reduction Σ Γ(nested_restore_marker marker owner parameters source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_marker marker owner parameters target)).
Proof.
 intro compatible.
 destruct(nested_restoration_non_iota_reduction_erasure _ _ _ reduced compatible)as[actual[chain erased]].
 exists actual. split;[exact chain|exact(eq_sym(lift_erasure_skeleton _ _ erased))].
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
Import PCUICNestedPositivitySyntax.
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
Fixpoint nested_restored_bodies marker owner parameters (Γ Γ':context):Type:=
 match Γ,Γ' with
 |[],[]=>True
 |d::Γ0,d'::Γ0'=>nested_restored_bodies marker owner parameters Γ0 Γ0' *
   match d.(decl_body),d'.(decl_body) with
   |Some b,Some b'=>lift_erasure(nested_restore_marker marker owner(map(lift #|Γ0| 0)parameters)b)b'
   |None,None=>True
   |_,_=>False end
 |_,_=>False end.
Lemma nested_restored_context_subst_erasure marker owner parameters Γ args s:
 context_subst Γ args s -> forall Γ',nested_restored_bodies marker owner parameters Γ Γ' ->
 ∑ s',context_subst Γ'(map(nested_restore_marker marker owner parameters)args)s' *
  All2 lift_erasure(map(nested_restore_marker marker owner parameters)s)s'.
Proof.
 induction 1 as[|Γ args s na sT t a supplied ih|Γ args s na sT b t supplied ih];
 intros [|[na' [b'|] t' s'] Γ'] related;cbn in related;try contradiction;
 try destruct related as[related body];try contradiction.
 - exists []. split;constructor.
 - destruct(ih _ related)as[s0[sub0 all0]].
   exists(nested_restore_marker marker owner parameters a::s0). rw map_app. cbn. split;[now constructor|].
   constructor;[apply lift_erasure_refl|exact all0].
 - destruct(ih _ related)as[s0[sub0 all0]].
   exists(subst s0 0 b'::s0). split;[now constructor|]. cbn. constructor;[|exact all0].
   eapply lift_erasure_trans.
   + pose proof(nested_restore_marker_substitution_erasure marker owner b s 0 parameters)as e.
     rw map_lift0 in e. exact e.
   + apply lift_erasure_subst;[exact all0|]. cbn. rw -(context_subst_length supplied). exact body.
Qed.
Lemma nested_restored_bodies_subst_context marker owner parameters σ Γ:
 test_context(no_ind_occ marker.(inductive_mind))Γ ->
 nested_restored_bodies marker owner parameters(subst_context σ 0 Γ)
  (subst_context(map(nested_restore_marker marker owner parameters)σ)0 Γ).
Proof.
 induction Γ as[|[na [b|] T s] Γ ih];intro free;[exact I| |];
 apply andb_and in free as[tail head];unfold test_decl in head;cbn in head;
 rw !subst_context_snoc;cbn;split;try exact(ih tail);try exact I.
 apply andb_and in head as[body _]. rw subst_context_length Nat.add_0_r.
 eapply lift_erasure_trans;[exact(nested_restore_marker_substitution_erasure marker owner b σ #|Γ| parameters)|].
 rw (nested_restore_marker_absent marker owner b _ body). apply lift_erasure_refl.
Qed.
Lemma nested_restored_iota_erasure marker owner parameters ind md cd npar p args br:
 #|args|=npar+context_assumptions cd.(cstr_args) ->
 test_context(no_ind_occ marker.(inductive_mind))(cstr_branch_context ind md cd) ->
 #|br.(bcontext)|=#|cd.(cstr_args)| ->
 lift_erasure(nested_restore_marker marker owner parameters
   (positivity_iota_red ind md cd npar p args br))
  (positivity_iota_red ind md cd npar
   (nested_restored_predicate marker owner parameters p)
   (map(nested_restore_marker marker owner parameters)args)
   (nested_restored_branch marker owner parameters br)).
Proof.
 intros count absent binders. unfold positivity_iota_red,pre_case_branch_context_gen,inst_case_context.
 cbn. set(C:=subst_instance p.(puinst)(cstr_branch_context ind md cd)).
 assert(freeC:test_context(no_ind_occ marker.(inductive_mind))C) by now apply nested_instance_context_absent.
 set(Ctx:=subst_context(List.rev p.(pparams))0 C).
 assert(assumptions:context_assumptions Ctx=#|skipn npar args|).
 { unfold Ctx,C. rw context_assumptions_subst_context context_assumptions_subst_instance
     cstr_branch_context_assumptions length_skipn count. lia. }
 pose proof(mk_ctx_subst_spec assumptions)as supplied.
 rw -(context_subst_subst_expand_lets _ _ _ _ 0 supplied).
 pose proof(nested_restored_bodies_subst_context marker owner parameters(List.rev p.(pparams))C freeC)as related.
 destruct(nested_restored_context_subst_erasure _ _ _ _ _ _ supplied _ related)as[s'[sub' all']].
 rw map_rev in sub'. rw skipn_map.
 rw -(context_subst_subst_expand_lets _ _ _ _ 0 sub').
 eapply lift_erasure_trans.
 - pose proof(nested_restore_marker_substitution_erasure marker owner br.(bbody)(mk_ctx_subst Ctx(skipn npar args))0 parameters)as e.
   rw map_lift0 in e. exact e.
 - apply lift_erasure_subst;[exact all'|]. cbn.
   rw -(context_subst_length supplied). unfold Ctx,C.
   rw subst_context_length subst_instance_length cstr_branch_context_length binders. apply lift_erasure_refl.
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
 ∑ next (st:positivity_step Σ Γ
   (nested_restore_marker marker owner parameters(tCase ci p(tConstruct ci.(ci_ind) k u args)branches))next),(positivity_drop st=false) *
  lift_erasure(nested_restore_marker marker owner parameters
    (positivity_iota_red ci.(ci_ind) md cd ci.(ci_npar) p args br))next.
Proof.
 exists(positivity_iota_red ci.(ci_ind) md cd ci.(ci_npar)
   (nested_restored_predicate marker owner parameters p)
   (map(nested_restore_marker marker owner parameters)args)
   (nested_restored_branch marker owner parameters br)). simple refine(_;(_,_)).
 - eapply pos_iota;try eassumption.
   + now rw nth_error_map branch_found.
   + now rw length_map.
   + cbn. now rw length_map.
 - reflexivity.
 - apply nested_restored_iota_erasure;try assumption.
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
Theorem nested_restoration_step_drop Γ source target
 (reduced:positivity_step Σ Γ source target):
 ∑ actual (st:positivity_step Σ Γ(nested_restore_marker marker owner parameters source)actual),
  (positivity_drop st=positivity_drop reduced) *
  lift_erasure(nested_restore_marker marker owner parameters target)actual.
Proof.
 induction reduced.
 - apply nested_restored_beta_step.
 - apply nested_restored_zeta_step.
 - destruct(nested_restored_delta_step Σ marker owner parameters wfΣ fresh Γ c u decl body ltac:(now apply declared_constant_from_gen) e0 i)as[st dropped].
   exists _,st. split;[exact dropped|apply lift_erasure_refl].
 - eapply nested_restored_iota_step;eassumption.
 - eapply nested_restored_cofix_projection;eassumption.
 - eexists. simple refine(_;(_,_));[eapply nested_restored_projection_step;eassumption|reflexivity|apply lift_erasure_refl].
 - eapply nested_restored_fix_step;eassumption.
 - destruct IHreduced as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped. eapply nested_restored_fix_argument;eassumption.
 - eexists. simple refine(_;(_,_));[cbn[nested_restore_marker];apply pos_up_app|reflexivity|apply lift_erasure_refl].
 - eexists. simple refine(_;(_,_));[cbn[nested_restore_marker];eapply pos_up_case;eassumption|reflexivity|apply lift_erasure_refl].
 - eexists. simple refine(_;(_,_));[cbn[nested_restore_marker];apply pos_up_proj|reflexivity|apply lift_erasure_refl].
 - match goal with unfolds:unfold_fix _ _=Some(?n,_), lifted:aa_arg _=tUp ?s ?s' ?x |- _ =>
     rename unfolds into unfolds0; rename lifted into lifted0 end.
   destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds0)as[restored[unfolded matches]].
   rw !nested_restore_marker_mkApps !map_app. cbn[map].
   eexists. simple refine(_;(_,_)).
   + eapply pos_up_fix_arg;[now apply nested_restored_fix_relevance|exact unfolded|now rw length_map|].
     unfold nested_restored_annot;cbn. rw lifted0. reflexivity.
   + reflexivity.
   + unfold nested_restored_annot;cbn. apply lift_erasure_refl.
 - destruct IHreduced as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped. eapply nested_restored_application_step;eassumption.
 - destruct IHreduced as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped. eapply nested_restored_case_step;eassumption.
 - destruct IHreduced as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped. eapply nested_restored_projection_congruence;eassumption.
 - destruct IHreduced as[actual[step[dropped same]]]. eexists. simple refine(_;(_,_)).
   + cbn[nested_restore_marker]. apply pos_step_upA. exact step.
   + cbn[positivity_drop]. exact dropped.
   + cbn[nested_restore_marker]. apply le_upA;[apply arity_shape_refl|exact same].
 - cbn[nested_restore_marker]. eexists. simple refine(_;(_,_)).
   + eapply pos_upA_beta;[eassumption|eassumption|apply nested_restore_pos_lift_value;eassumption].
   + reflexivity.
   + rw nested_restore_marker_up_at. cbn[nested_restore_marker]. unfold subst1. eapply lift_erasure_up_at.
     * apply subst_arity_concl;eassumption.
     * apply subst_arity_concl;eassumption.
     * apply arity_shape_subst_pointwise;[exact(nested_restore_values_shape marker owner parameters [_])|apply arity_shape_refl].
     * apply lift_erasure_refl.
 - cbn[nested_restore_marker]. eexists. simple refine(_;(_,_));
   [apply pos_upA_app;[eassumption|apply nested_restore_pos_drop_value;eassumption]|reflexivity|apply lift_erasure_refl].
 - eexists. simple refine(_;(_,_));
   [cbn[nested_restore_marker];eapply pos_upA_case;[eassumption|eassumption|apply nested_restore_pos_elim_value;eassumption]
   |reflexivity|apply lift_erasure_refl].
 - eexists. simple refine(_;(_,_));
   [cbn[nested_restore_marker];apply pos_upA_proj;apply nested_restore_pos_elim_value;eassumption
   |reflexivity|apply lift_erasure_refl].
 - match goal with unfolds:unfold_fix _ _=Some(?n,_), lifted:aa_arg _=tUpA _ _ _ |- _ =>
     rename unfolds into unfolds0; rename lifted into lifted0 end.
   destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds0)as[restored[unfolded matches]].
   rw !nested_restore_marker_mkApps !map_app. cbn[map].
   eexists. simple refine(_;(_,_)).
   + eapply pos_upA_fix_arg;[now apply nested_restored_fix_relevance|exact unfolded|now rw length_map| |].
     * unfold nested_restored_annot;cbn. rw lifted0. reflexivity.
     * apply nested_restore_pos_elim_value;eassumption.
   + reflexivity.
   + unfold nested_restored_annot;cbn. apply lift_erasure_refl.
 - cbn[nested_restore_marker]. eexists. simple refine(_;(_,_));[apply pos_upA_up|reflexivity|apply lift_erasure_refl].
 - cbn[nested_restore_marker]. eexists. simple refine(_;(_,_)).
   + eapply pos_upA_cofix;[eassumption|eassumption|apply nested_restore_pos_cofix_value;eassumption].
   + reflexivity.
   + rw nested_restore_marker_up_at. cbn[nested_restore_marker]. unfold subst1. eapply lift_erasure_up_at.
     * apply subst_arity_concl;eassumption.
     * apply subst_arity_concl;eassumption.
     * apply arity_shape_subst_pointwise;[exact(nested_restore_values_shape marker owner parameters [_])|apply arity_shape_refl].
     * apply lift_erasure_refl.
Qed.
Theorem nested_restoration_step_erasure Γ source target
 (reduced:positivity_step Σ Γ source target):
 ∑ actual,positivity_step Σ Γ(nested_restore_marker marker owner parameters source)actual *
  lift_erasure(nested_restore_marker marker owner parameters target)actual.
Proof.
 destruct(nested_restoration_step_drop _ _ _ reduced)as[actual[step[_ same]]]. exact(actual;(step,same)).
Qed.
Theorem nested_restoration_reduction_erasure Γ source target
 (reduced:positivity_reduction Σ Γ source target):
 ∑ actual,positivity_reduction Σ Γ(nested_restore_marker marker owner parameters source)actual *
  lift_erasure(nested_restore_marker marker owner parameters target)actual.
Proof.
 induction reduced as[t|t u v first rest ih].
 - eexists. split;[apply pos_red_refl|apply lift_erasure_refl].
 - destruct(nested_restoration_step_erasure _ _ _ first)as[actual[step same]].
   destruct ih as[endpoint[chain target_same]].
   destruct(lift_erasure_reduction_simulation Σ Γ Γ _ _ _ chain same)
     as[endpoint'[followed alignment]].
   exists endpoint'. split;[eapply pos_red_step;eassumption|].
   exact(lift_erasure_trans _ _ _ target_same alignment).
Qed.
Theorem nested_restoration_step Γ source target
 (reduced:positivity_step Σ Γ source target):
 ∑ actual,positivity_step Σ Γ(nested_restore_marker marker owner parameters source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_marker marker owner parameters target)).
Proof.
 destruct(nested_restoration_step_erasure _ _ _ reduced)as[actual[step erased]].
 exists actual. split;[exact step|exact(eq_sym(lift_erasure_skeleton _ _ erased))].
Qed.
Theorem nested_restoration_reduction Γ source target
 (reduced:positivity_reduction Σ Γ source target):
 ∑ actual,positivity_reduction Σ Γ(nested_restore_marker marker owner parameters source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_marker marker owner parameters target)).
Proof.
 destruct(nested_restoration_reduction_erasure _ _ _ reduced)as[actual[chain erased]].
 exists actual. split;[exact chain|exact(eq_sym(lift_erasure_skeleton _ _ erased))].
Qed.
End CompleteSimulation.
