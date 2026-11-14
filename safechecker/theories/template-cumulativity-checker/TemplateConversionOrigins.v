From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralComparison.
(* Distributed under the terms of the MIT license. *)
(** Type origins and the two-context order and graph.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionOriginProgress] *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionVerdicts TemplateConversionComparisonRanks TemplateCheckCompleteness PCUICSafeConversionComplete PCUICConversionCongruence.
From Stdlib Require ssreflect ssrbool Lia.
From Equations Require Equations.
Module TemplateConversionOriginProgress.

End TemplateConversionOriginProgress.

(** * [TemplateConversionTypeOrigins] *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingBoundary PCUICEquality.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require PCUICCertifiedComparisonOrder PCUICSafeConversionElChains.
Module TemplateConversionTypeOrigins.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Type comparisons retain independent sorting judgments. Unlike a value
    request, they need not admit a common type before comparison accepts. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICEquality.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
Import PCUICContextConversionTyp.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionComparisonRanks.TemplateConversionComparisonProgress TemplateConversionOriginProgress TemplateCheckCompleteness PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Requests.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.

Record template_type_origin := {
  types_left : view_problem (Σ := Σ);
  types_right : view_problem (Σ := Σ);
  types_left_sort : sort;
  types_right_sort : sort;
  types_left_kind : types_left.(problem_kind) = CompareValue;
  types_right_kind : types_right.(problem_kind) = CompareValue;
  types_left_shape : types_left.(problem_type) = tSort types_left_sort;
  types_right_shape : types_right.(problem_type) = tSort types_right_sort;
  (** The two contexts are related by context moves (TO_REVIEW note 43): a
      product codomain comparison runs under domains that may differ by a lift,
      which a [Chain] relates but conversion does not. *)
  types_contexts : ∥ PCUICSafeConversionElChains.ctx_moves (Σ := Σ)
    types_left.(problem_context) types_right.(problem_context) ∥
}.

Inductive template_simulation_request :=
| simulation_value (p : origin_view_problem (Σ := Σ))
| simulation_types (p : template_type_origin).

Definition simulation_left (p : template_simulation_request) : view_problem (Σ := Σ) :=
  match p with simulation_value q => q.(origin_request) | simulation_types q => q.(types_left) end.
Definition simulation_right (p : template_simulation_request) : view_problem (Σ := Σ) :=
  match p with simulation_value q => origin_problem q.(request_origin) | simulation_types q => q.(types_right) end.

Definition template_simulation_represents p certificates : Prop :=
  exists left right, certificates = [left; right] /\
    view_problem_represents (simulation_left p) left /\
    view_problem_represents (simulation_right p) right.
Definition template_simulation_supported p :=
  ∥ {certificates & template_simulation_represents p certificates} ∥.
Definition template_simulation_lt := supported_retained_forest_request_lt template_simulation_represents.

Lemma template_simulation_origin_lower child parent : origin_forest_lt child parent ->
  template_simulation_lt (simulation_value child) (simulation_value parent).
Proof. exact (fun lower => lower). Qed.

Lemma template_simulation_components_lower child parent
  (supported : template_simulation_supported parent)
  (left : view_problem_retained_lt (simulation_left child) (simulation_left parent))
  (right : view_problem_retained_lt (simulation_right child) (simulation_right parent)) :
  template_simulation_lt child parent.
Proof.
  split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
  destruct left as [_ left], right as [_ right].
  destruct (left l hl) as [l' [hl' smallerL]].
  destruct (right r hr) as [r' [hr' smallerR]].
  exists [l';r']. split; [exists l',r'; repeat split; assumption|].
  unfold comparison_forest_lt, comparison_certificate_lt in *.
  cbn [comparison_forest_size]. lia.
Qed.

End Requests.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition template_type_self Γ A s (typed : ∥ typing Σ Γ A (tSort s) ∥) : view_problem (Σ := Σ).
Proof.
  refine {| problem_context := Γ; problem_left := A; problem_right := A;
    problem_type := tSort s; problem_sort := Sort.super s; problem_kind := CompareValue;
    problem_left_typed := typed; problem_right_typed := typed; problem_type_sorted := _ |}.
  destruct typed as [typed]. exact (sq (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed))).
Defined.

Lemma template_type_origin_left (p : template_type_origin (Σ := Σ)) :
  ∥ typing Σ p.(types_left).(problem_context) p.(types_left).(problem_left) (tSort p.(types_left_sort)) ∥.
Proof. pose proof p.(types_left).(problem_left_typed) as typed. now rw p.(types_left_shape) in typed. Qed.
Lemma template_type_origin_right (p : template_type_origin (Σ := Σ)) :
  ∥ typing Σ p.(types_right).(problem_context) p.(types_right).(problem_left) (tSort p.(types_right_sort)) ∥.
Proof. pose proof p.(types_right).(problem_left_typed) as typed. now rw p.(types_right_shape) in typed. Qed.
Lemma template_type_origin_right_common (p : template_type_origin (Σ := Σ)) :
  ∥ typing Σ p.(types_left).(problem_context) p.(types_right).(problem_left) (tSort p.(types_right_sort)) ∥.
Proof.
  pose proof (template_type_origin_left p) as [left].
  pose proof (template_type_origin_right p) as [right].
  pose proof p.(types_contexts) as [contexts]. apply sq.
  exact (PCUICSafeConversionElChains.ctx_moves_typing wfΣ contexts right).
Qed.
End Typing.

Section Decisions.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).

Definition template_type_origin_conversion (p : template_type_origin (Σ := Σ)) : Prop :=
  ∥ convSpec0 typing Σ p.(types_left).(problem_context)  p.(types_left).(problem_left)
    p.(types_right).(problem_left) (tSort p.(types_left_sort)) ∥.

(** This decision is used only in the simulation proof. Sort agreement makes
    the request a usual annotated comparison; disagreement refutes conversion
    by uniqueness of the right type's sort. *)
Definition template_type_origin_decide (p : template_type_origin (Σ := Σ)) :
  conversion_result (template_type_origin_conversion p).
Proof.
  pose proof (template_type_origin_left p) as left.
  pose proof (template_type_origin_right_common wfΣ p) as right.
  assert (ws : wf_sort Σ p.(types_left_sort)).
  { destruct left as [left]. exact (typing_wf_sort wfΣ left). }
  destruct (normal_sort_eqb Σ p.(types_left_sort) p.(types_right_sort)) eqn:sorts.
  - apply normal_sort_eqb_spec in sorts.
    exact (isconv_term_view (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) left
      (retarget_sort (sq wfΣ) right sorts ws) (sort_of_sort_typing (typing_context left) ws)).
  - refine (ConvError (shape_rejection_error p.(types_left).(problem_left) p.(types_right).(problem_left)) _).
    intros [converted]. destruct right as [right].
    pose proof (same := sort_of_type_unique wfΣ hNorm hInj (conv_typing wfΣ _  _ _ _ converted).2 right).
    apply normal_sort_eqb_spec in same. rw sorts in same. discriminate same.
Defined.

Lemma template_sorted_problem_nonproof (p : view_problem (Σ := Σ)) s
  (shape : p.(problem_type) = tSort s) : Sort.is_sprop p.(problem_sort) = false.
Proof.
  pose proof p.(problem_left_typed) as [typed].
  pose proof p.(problem_type_sorted) as [sorted]. rw shape in typed, sorted.
  pose proof (canonical := type_Sort Σ _ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)).
  rw (sort_is_prop_unique wfΣ hNorm hInj sorted canonical). now destruct s.
Qed.

Lemma template_type_product_select (parent child : template_type_origin (Σ := Σ))
  na sa sb dom cod nb sa' sb' dom' cod'
  (left_shape : parent.(types_left).(problem_left) = tProd na sa sb dom cod)
  (right_shape : parent.(types_right).(problem_left) = tProd nb sa' sb' dom' cod')
  (supported : template_simulation_supported (simulation_types parent))
  (left : product_request_component parent.(types_left).(problem_context) na sa sb dom cod child.(types_left))
  (right : product_request_component parent.(types_right).(problem_context) nb sa' sb' dom' cod' child.(types_right)) :
  template_simulation_lt (simulation_types child) (simulation_types parent).
Proof.
  assert (left_supported : view_problem_supported parent.(types_left)).
  { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
  assert (right_supported : view_problem_supported parent.(types_right)).
  { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
  apply (template_simulation_components_lower _ _ supported).
  - unshelve eapply (retained_product_component_lower (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
      parent.(types_left) na sa sb dom cod parent.(types_left_sort) parent.(types_left_kind)
      parent.(types_left_shape) (template_sorted_problem_nonproof _ _ parent.(types_left_shape))
      _ left_supported child.(types_left) left).
    rw left_shape. exact (sq (C.dn_red_refl Σ _ _)).
  - unshelve eapply (retained_product_component_lower (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
      parent.(types_right) nb sa' sb' dom' cod' parent.(types_right_sort) parent.(types_right_kind)
      parent.(types_right_shape) (template_sorted_problem_nonproof _ _ parent.(types_right_shape))
      _ right_supported child.(types_right) right).
    rw right_shape. exact (sq (C.dn_red_refl Σ _ _)).
Qed.

End Decisions.
End TemplateConversionTypeOrigins.

(** * [TemplateConversionTwoContextsOrder] *)
From MetaRocq.PCUIC Require PCUICAstUtils.
From MetaRocq.SafeChecker Require TemplateConversionHeadRanks.
Module TemplateConversionTwoContextsOrder.

End TemplateConversionTwoContextsOrder.

(** * [TemplateConversionTwoContextsGraph] *)
From MetaRocq.Template Require TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateConversionPartial TemplateConversionTwoContexts.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.Utils Require PartialFixpoint.
From Partial Require Util Partial PFix.
Module TemplateConversionTwoContextsGraph.
Arguments existT {A P}.
(** Execution rules for comparisons that retain each operand's context. *)
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateSyntaxEquality PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Execution.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_backend_and_true first next result :
 exec first (Some true) -> exec (next tt) result ->
 exec (TemplateSplit.and_then first next) result.
Proof. intros accepted rest. unfold TemplateSplit.and_then. eapply template_backend_bind; eassumption. Qed.

Lemma template_backend_and_false first next :
 exec first (Some false) -> exec (TemplateSplit.and_then first next) (Some false).
Proof.
 intro rejected. unfold TemplateSplit.and_then.
 eapply template_backend_bind; [exact rejected|constructor].
Qed.

(** The imported local evaluator still exposes its calls as effects. In
    particular, its singleton comparisons use diagonal two-context requests. *)
Lemma template_backend_import_bind {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) x result :
 exec (template_split_import tree) x -> exec (template_split_import (k x)) result ->
 exec (template_split_import (orec_bind tree k)) result.
Proof.
 induction tree as [a|P next ih|q next ih] in x |- *.
 - cbn [template_split_import orec_bind]. intros first last.
   apply orec_returns_ret_inv in first. now subst x.
 - cbn [template_split_import orec_bind]. intros first last.
   depelim first. econstructor. eapply ih; eassumption.
 - destruct q; cbn [template_split_import orec_bind]; intros first last.
   all: destruct (orec_returns_call_inv body _ _ _ first) as [value [called continued]].
   all: econstructor; [exact called|]; eapply ih; eassumption.
Qed.

Lemma template_backend_import_bind_inv {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) result :
 exec (template_split_import (orec_bind tree k)) result ->
 exists x, exec (template_split_import tree) x /\
   exec (template_split_import (k x)) result.
Proof.
 induction tree as [a|P next ih|q next ih].
 - cbn [template_split_import orec_bind]. intro last.
   exists a. split; [constructor|exact last].
 - cbn [template_split_import orec_bind]. intro execution. depelim execution.
   destruct (ih h execution) as [x [first last]].
   exists x. split; [econstructor; exact first|exact last].
 - destruct q; cbn [template_split_import orec_bind]; intro execution;
     depelim execution.
   all: destruct (ih value execution) as [x [first last]];
     exists x; split; [econstructor; eassumption|exact last].
Qed.

Lemma template_backend_import_action_bind {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) x result :
 exec (template_split_import tree) (Some x) ->
 exec (template_split_import (k x)) result ->
 exec (template_split_import (TemplatePartial.action_bind tree k)) result.
Proof. intros first last. eapply template_backend_import_bind; eassumption. Qed.

Lemma template_backend_import_action_bind_inv {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) result :
 exec (template_split_import (TemplatePartial.action_bind tree k)) result ->
 (exec (template_split_import tree) None /\ result = None) \/
 exists x, exec (template_split_import tree) (Some x) /\
   exec (template_split_import (k x)) result.
Proof.
 intro execution.
 destruct (template_backend_import_bind_inv tree _ result execution) as [[x|] [first last]].
 - right. exists x. exact (conj first last).
 - left. split; [exact first|].
   symmetry. exact (orec_returns_ret_inv body None result last).
Qed.

Lemma template_backend_import_call_inv q result :
 exec (template_split_import (o_rec q o_ret)) result ->
 graph body (split_local q) result.
Proof.
 destruct q; cbn [template_split_import]; intro execution;
 destruct (orec_returns_call_inv body _ _ _ execution) as [value [called returned]];
 apply (orec_returns_ret_inv body) in returned; subst result.
 - exact called.
 - exact called.
 - exact called.
 - apply (orec_returns_graph body (split_local (request_compare Γ A s t u))).
   template_split_unfold backend.
   pose proof (tree := orec_graph_returns body _ _ _ called).
   match type of tree with ?run (?step ?q) ?result =>
     change (orec_returns body (@template_split_body declarations universes backend q) result) in tree;
     rw (@template_split_body_step declarations universes backend q eq_refl) in tree end. exact tree.
 - apply (orec_returns_graph body (split_local (request_neutral Γ t u))).
   template_split_unfold backend.
   pose proof (tree := orec_graph_returns body _ _ _ called).
   match type of tree with ?run (?step ?q) ?result =>
     change (orec_returns body (@template_split_body declarations universes backend q) result) in tree;
     rw (@template_split_body_step declarations universes backend q eq_refl) in tree end. exact tree.
Qed.

Lemma template_backend_import_head Γ t result :
 graph body (split_local (request_whnf Γ t)) result ->
 exec (template_split_import (TemplatePartial.call_whnf Γ t)) result.
Proof. apply template_backend_call. Qed.

Lemma template_backend_import_infer Γ t result :
 graph body (split_local (request_infer Γ t)) result ->
 exec (template_split_import (TemplatePartial.infer Γ t)) result.
Proof. apply template_backend_call. Qed.

Lemma template_backend_import_sort Γ t result :
 graph body (split_local (request_sort Γ t)) result ->
 exec (template_split_import (TemplatePartial.sort_of Γ t)) result.
Proof. apply template_backend_call. Qed.

Lemma template_backend_whnf_step Γ t result :
 exec (template_split_import (TemplatePartial.whnf_step declarations universes Γ t)) result ->
 graph body (split_local (request_whnf Γ t)) result.
Proof. intro ready. apply (orec_returns_graph body (split_local (request_whnf Γ t))).
 template_split_unfold backend. exact ready. Qed.

Lemma template_backend_local_compare Γ A s t u result :
 graph body (split_local (request_compare Γ A s t u)) result <->
 graph body (split_compare Γ A s Γ A s t u) result.
Proof.
 split; intro ready.
 - apply (orec_returns_graph body (split_compare Γ A s Γ A s t u)).
   template_split_unfold backend.
   pose proof (tree := orec_graph_returns body _ _ _ ready).
   match type of tree with ?run (?step ?q) ?result =>
     change (orec_returns body (@template_split_body declarations universes backend q) result) in tree;
     rw (@template_split_body_step declarations universes backend q eq_refl) in tree end. exact tree.
 - apply (orec_returns_graph body (split_local (request_compare Γ A s t u))).
   template_split_unfold backend.
   pose proof (tree := orec_graph_returns body _ _ _ ready).
   match type of tree with ?run (?step ?q) ?result =>
     change (orec_returns body (@template_split_body declarations universes backend q) result) in tree;
     rw (@template_split_body_step declarations universes backend q eq_refl) in tree end. exact tree.
Qed.

Lemma template_backend_local_neutral Γ t u result :
 graph body (split_local (request_neutral Γ t u)) result <->
 graph body (split_neutral Γ Γ t u) result.
Proof.
 split; intro ready.
 - apply (orec_returns_graph body (split_neutral Γ Γ t u)).
   template_split_unfold backend.
   pose proof (tree := orec_graph_returns body _ _ _ ready).
   match type of tree with ?run (?step ?q) ?result =>
     change (orec_returns body (@template_split_body declarations universes backend q) result) in tree;
     rw (@template_split_body_step declarations universes backend q eq_refl) in tree end. exact tree.
 - apply (orec_returns_graph body (split_local (request_neutral Γ t u))).
   template_split_unfold backend.
   pose proof (tree := orec_graph_returns body _ _ _ ready).
   match type of tree with ?run (?step ?q) ?result =>
     change (orec_returns body (@template_split_body declarations universes backend q) result) in tree;
     rw (@template_split_body_step declarations universes backend q eq_refl) in tree end. exact tree.
Qed.

Lemma template_backend_whnf_sort Γ s :
 graph body (split_local (request_whnf Γ (Ast.tSort s))) (Some (Ast.tSort s)).
Proof. apply (orec_returns_graph body (split_local (request_whnf Γ (Ast.tSort s)))). template_split_unfold backend. constructor. Qed.

Lemma template_backend_whnf_product Γ na A B :
 graph body (split_local (request_whnf Γ (Ast.tProd na A B))) (Some (Ast.tProd na A B)).
Proof. apply (orec_returns_graph body (split_local (request_whnf Γ (Ast.tProd na A B)))). template_split_unfold backend. constructor. Qed.

Lemma template_backend_whnf_nat Γ ind value :
 graph body (split_local (request_whnf Γ (Ast.tNat ind value))) (Some (Ast.native_nat_constructor ind value)).
Proof.
 apply template_backend_whnf_step. cbn [TemplatePartial.whnf_step].
 apply template_backend_import_head. unfold Ast.native_nat_constructor.
 destruct (NatLit.pred_view value).
 - apply template_backend_whnf_step. cbn [Ast.mkApps TemplatePartial.whnf_step].
   eapply template_backend_import_action_bind.
   + apply template_backend_import_head. apply template_backend_whnf_step. constructor.
   + constructor.
 - apply template_backend_whnf_step. constructor.
Qed.

Lemma template_native_disjoint_stopped Γ left right
 (stopped : graph body (split_local (request_whnf Γ left)) (Some left)) :
 template_native_disjoint left right = false.
Proof.
 destruct left; cbn [template_native_disjoint]; try reflexivity.
 exfalso. pose proof (graph_functional body _ _ _ stopped
   (template_backend_whnf_nat Γ ind value)) as impossible.
 unfold Ast.native_nat_constructor in impossible.
 destruct (NatLit.pred_view value); discriminate impossible.
Qed.

Lemma template_backend_telescope_assum Γ Δ values values' d e tel tel' x xs y ys answer result
 (relevance : eqb d.(TemplateBasicAst.decl_name).(binder_relevance)
   e.(TemplateBasicAst.decl_name).(binder_relevance) = true)
 (left : d.(TemplateBasicAst.decl_body) = None) (right : e.(TemplateBasicAst.decl_body) = None)
 (argument : graph body (split_compare Γ (Ast.subst0 values d.(TemplateBasicAst.decl_type))
   (template_relevance_sort d.(TemplateBasicAst.decl_name).(binder_relevance))
   Δ (Ast.subst0 values' e.(TemplateBasicAst.decl_type))
   (template_relevance_sort e.(TemplateBasicAst.decl_name).(binder_relevance)) x y) (Some answer))
 (rest : exec (if answer then TemplateSplit.telescope Γ Δ (x::values) (y::values') tel tel' xs ys
   else TemplateSplit.pure (Some false)) result) :
 exec (TemplateSplit.telescope Γ Δ values values' (d::tel) (e::tel') (x::xs) (y::ys)) result.
Proof.
 cbn [TemplateSplit.telescope]. rw relevance left right.
 unfold TemplateSplit.and_then. eapply template_backend_bind;
   [apply template_backend_compare; exact argument|exact rest].
Qed.

Lemma template_backend_telescope_def Γ Δ values values' d e tel tel' xs ys b b' result
 (relevance : eqb d.(TemplateBasicAst.decl_name).(binder_relevance)
   e.(TemplateBasicAst.decl_name).(binder_relevance) = true)
 (left : d.(TemplateBasicAst.decl_body) = Some b) (right : e.(TemplateBasicAst.decl_body) = Some b')
 (rest : exec (TemplateSplit.telescope Γ Δ (Ast.subst0 values b :: values)
   (Ast.subst0 values' b' :: values') tel tel' xs ys) result) :
 exec (TemplateSplit.telescope Γ Δ values values' (d::tel) (e::tel') xs ys) result.
Proof. cbn [TemplateSplit.telescope]. rw relevance left right. exact rest. Qed.

(** Function eta uses the two exposed products and two extended contexts.
    Neither operand is normalized or retyped in the other context. *)
Lemma template_backend_function_eta Γ Δ A B s r t u f g na dom cod nb dom' cod' result
 (shortcut : template_partial_shortcut t u = false)
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (binary : template_native_disjoint t u = false)
 (left : graph body (split_local (request_whnf Γ A)) (Some (Ast.tProd na dom cod)))
 (right : graph body (split_local (request_whnf Δ B)) (Some (Ast.tProd nb dom' cod')))
 (names : eqb na.(binder_relevance) nb.(binder_relevance) = true)
 (left_term : graph body (split_local (request_whnf Γ t)) (Some f))
 (right_term : graph body (split_local (request_whnf Δ u)) (Some g))
 (continued : graph body (split_compare (Ast.Env.vass na dom :: Γ) cod s
   (Ast.Env.vass nb dom' :: Δ) cod' r
   (Ast.mkApps (Ast.lift 1 0 f) [Ast.tRel 0])
   (Ast.mkApps (Ast.lift 1 0 g) [Ast.tRel 0])) result) :
 graph body (split_compare Γ A s Δ B r t u) result.
Proof.
 apply (orec_returns_graph body (split_compare Γ A s Δ B r t u)).
 template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) result).
 unfold TemplateSplit.compare_step. rw shortcut nonproof binary.
 eapply template_backend_bind; [apply template_backend_head; exact left|].
 eapply template_backend_bind; [apply template_backend_head; exact right|]. cbn [binder_relevance]. rw names.
 eapply template_backend_bind; [apply template_backend_head; exact left_term|].
 eapply template_backend_bind; [apply template_backend_head; exact right_term|].
 apply template_backend_compare. exact continued.
Qed.

Lemma template_backend_compare_shortcut Γ A s Δ B r t u
 (shortcut : template_partial_shortcut t u = true) :
 graph body (split_compare Γ A s Δ B r t u) (Some true).
Proof.
 apply (orec_returns_graph body (split_compare Γ A s Δ B r t u)).
 template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some true)).
 unfold TemplateSplit.compare_step. rw shortcut. constructor.
Qed.

Lemma template_backend_compare_products Γ Δ na A B nb D E result
 (shortcut : template_partial_shortcut (Ast.tProd na A B) (Ast.tProd nb D E) = false)
 (continued : exec
   (if eqb na.(binder_relevance) nb.(binder_relevance) then
     TemplateSplit.and_then (TemplateSplit.types Γ Δ A D)
       (fun _ => TemplateSplit.types (Ast.Env.vass na A :: Γ) (Ast.Env.vass nb D :: Δ) B E)
    else TemplateSplit.pure (Some false)) result) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tProd na A B) (Ast.tProd nb D E)) result.
Proof.
 apply (orec_returns_graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tProd na A B) (Ast.tProd nb D E))).
 template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.tProd na A B) (Ast.tProd nb D E)) result).
 unfold TemplateSplit.compare_step. rw shortcut.
 cbn [Sort.is_sprop Sort.super template_native_disjoint].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_product|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_product|].
 cbn [AstUtils.decompose_app]. exact continued.
Qed.

Lemma template_backend_compare_sorts Γ Δ x y
 (shortcut : template_partial_shortcut (Ast.tSort x) (Ast.tSort y) = false) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tSort x) (Ast.tSort y))
   (universes.(template_sort_compare) x y).
Proof.
 apply (orec_returns_graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tSort x) (Ast.tSort y))).
 template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.tSort x) (Ast.tSort y)) (universes.(template_sort_compare) x y)).
 unfold TemplateSplit.compare_step. rw shortcut. cbn [Sort.is_sprop Sort.super template_native_disjoint].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 constructor.
Qed.

Lemma template_backend_compare_sort_product Γ Δ x na A B (product_left : bool) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (if product_left then Ast.tProd na A B else Ast.tSort x)
   (if product_left then Ast.tSort x else Ast.tProd na A B)) (Some false).
Proof.
 destruct product_left.
 all: apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)).
 all: template_split_unfold backend.
 all: cbn [TemplateSplit.step TemplateSplit.compare_step template_partial_shortcut
   eqb_template_term template_surface_step Sort.is_sprop Sort.super].
 all: eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 all: eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 all: eapply template_backend_bind;
   [apply template_backend_head; first [apply template_backend_whnf_product|apply template_backend_whnf_sort]|].
 all: eapply template_backend_bind;
   [apply template_backend_head; first [apply template_backend_whnf_product|apply template_backend_whnf_sort]|].
 all: apply template_backend_neutral.
 all: apply (orec_returns_graph body (split_neutral _ _ _ _));
   template_split_unfold backend; constructor.
Qed.

End Execution.
Definition template_split_import_action_bind declarations universes :=
  @template_backend_import_action_bind declarations universes (template_completed_backend declarations universes).
Arguments template_split_import_action_bind _ _ {X Y}.
Definition template_split_import_action_bind_inv declarations universes :=
  @template_backend_import_action_bind_inv declarations universes (template_completed_backend declarations universes).
Arguments template_split_import_action_bind_inv _ _ {X Y}.
Definition template_split_import_call_inv declarations universes :=
  @template_backend_import_call_inv declarations universes (template_completed_backend declarations universes).
Definition template_split_import_head declarations universes :=
  @template_backend_import_head declarations universes (template_completed_backend declarations universes).
Definition template_split_import_infer declarations universes :=
  @template_backend_import_infer declarations universes (template_completed_backend declarations universes).
Definition template_split_import_sort declarations universes :=
  @template_backend_import_sort declarations universes (template_completed_backend declarations universes).
Definition template_split_whnf_step declarations universes :=
  @template_backend_whnf_step declarations universes (template_completed_backend declarations universes).
Definition template_split_whnf_sort declarations universes :=
  @template_backend_whnf_sort declarations universes (template_completed_backend declarations universes).

Section Entry.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_infer_entry Γ t u A B J sJ result
 (left : graph body (split_local (request_infer Γ t)) (Some A))
 (right : graph body (split_local (request_infer Γ u)) (Some B))
 (joined : template_join_with (template_split_run declarations universes) Γ A B ↦ Some (Some J))
 (sorted : graph body (split_local (request_sort Γ J)) (Some sJ))
 (continued : template_split_run declarations universes (split_compare Γ J sJ Γ J sJ t u) ↦ result) :
 infer_template_conversion_split declarations universes Γ t u ↦ result.
Proof.
 unfold infer_template_conversion_split, infer_template_conversion_with.
 eapply hasdef_bind with (w := Some A); [apply template_split_graph_value; exact left|].
 eapply hasdef_bind with (w := Some B); [apply template_split_graph_value; exact right|].
 eapply hasdef_bind with (w := Some (Some J)); [exact joined|].
 eapply hasdef_bind with (w := Some sJ); [apply template_split_graph_value; exact sorted|].
 exact continued.
Qed.

(** Two types without a join: the comparison answers [false]. *)
Lemma template_split_infer_entry_disjoint Γ t u A B
 (left : graph body (split_local (request_infer Γ t)) (Some A))
 (right : graph body (split_local (request_infer Γ u)) (Some B))
 (joined : template_join_with (template_split_run declarations universes) Γ A B ↦ Some None) :
 infer_template_conversion_split declarations universes Γ t u ↦ Some false.
Proof.
 unfold infer_template_conversion_split, infer_template_conversion_with.
 eapply hasdef_bind with (w := Some A); [apply template_split_graph_value; exact left|].
 eapply hasdef_bind with (w := Some B); [apply template_split_graph_value; exact right|].
 eapply hasdef_bind with (w := Some None); [exact joined|].
 apply hasdef_ret.
Qed.

End Entry.
End TemplateConversionTwoContextsGraph.

Export TemplateConversionOriginProgress TemplateConversionTypeOrigins TemplateConversionTwoContextsOrder TemplateConversionTwoContextsGraph.
