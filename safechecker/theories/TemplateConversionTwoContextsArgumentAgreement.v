(* Distributed under the terms of the MIT license. *)
(** Accepted dependent arguments extend the relation between substitutions.
    Each recursive request retains the right argument's own context and type;
    the common typing needed by declarative conversion is proof-only data. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
 PCUICCtxInst PCUICContextSubst PCUICLiftSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTranslation
 TemplateConversionTypeOrigins TemplateConversionPartialOrder PCUICCertifiedComparisonOrder
 PCUICSafeConversionView PCUICConversionCongruence
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsFunctions TemplateConversionTwoContextsRelevance
 TemplateConversionTwoContextsTelescopes TemplateConversionTwoContextsDeclaredArguments
 TemplateConversionTelescope TemplateConversionCaseTelescope PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_value_agreement {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (p : origin_view_problem (Σ := Σ)) : Prop :=
 exists answer, graph (TemplateSplit.step declarations (template_constraint_universes Σ))
   (split_compare (trans_local p.(origin_request).(problem_context))
     (trans p.(origin_request).(problem_type)) p.(origin_request).(problem_sort)
     (trans_local p.(request_origin).(origin_context))
     (trans p.(request_origin).(origin_type)) p.(request_origin).(origin_sort)
     (trans p.(origin_request).(problem_left)) (trans p.(origin_request).(problem_right))) (Some answer) /\
   (answer = true <->
     ∥ cumulSpec0 typing Σ p.(origin_request).(problem_context) Conv
       p.(origin_request).(problem_left) p.(origin_request).(problem_right)
       p.(origin_request).(problem_type) ∥).

Lemma template_split_value_agreement_progress {cf : checker_flags} {Σ : global_env_ext}
 declarations (p : origin_view_problem (Σ := Σ)) :
 template_split_value_agreement declarations p -> template_split_value_progress declarations p.
Proof. intros [answer [computed correct]]. exists answer. exact computed. Qed.

Lemma template_split_shortcut_answer declarations universes Γ A s Δ B r a b answer
 (computed : graph (TemplateSplit.step declarations universes)
   (split_compare Γ A s Δ B r a b) (Some answer))
 (shortcut : template_partial_shortcut a b = true) : answer = true.
Proof.
 pose proof (accepted := template_split_compare_shortcut declarations universes
   Γ A s Δ B r a b shortcut).
 pose proof (graph_functional (TemplateSplit.step declarations universes)
   (split_compare Γ A s Δ B r a b) _ _ computed accepted) as same.
 now injection same.
Qed.

(** Irrelevance is decided before inspecting either term or assigned type. *)
Lemma template_split_irrelevant_value_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 declarations (p : origin_view_problem (Σ := Σ))
 (proof_sort : Sort.is_sprop p.(origin_request).(problem_sort) = true) :
 template_split_value_agreement declarations p.
Proof.
 assert (own_proof : Sort.is_sprop p.(request_origin).(origin_sort) = true).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) p.(request_origin)). exact proof_sort. }
 exists true. split.
 - apply (orec_returns_graph _ (split_compare _ _ _ _ _ _ _ _)).
   change (orec_returns (TemplateSplit.step declarations (template_constraint_universes Σ))
     (TemplateSplit.compare_step declarations (template_constraint_universes Σ)
       (trans_local p.(origin_request).(problem_context))
       (trans p.(origin_request).(problem_type)) p.(origin_request).(problem_sort)
       (trans_local p.(request_origin).(origin_context))
       (trans p.(request_origin).(origin_type)) p.(request_origin).(origin_sort)
       (trans p.(origin_request).(problem_left)) (trans p.(origin_request).(problem_right))) (Some true)).
   unfold TemplateSplit.compare_step. rw proof_sort own_proof.
   destruct (template_partial_shortcut _ _); constructor.
 - split; [intro accepted|reflexivity].
   destruct p.(origin_request).(problem_left_typed) as [left].
   destruct p.(origin_request).(problem_right_typed) as [right].
   destruct p.(origin_request).(problem_type_sorted) as [sorted].
   apply sq. apply cumul_PI; [exact left|exact right|].
   exists p.(origin_request).(problem_sort). split; [exact sorted|].
   destruct p.(origin_request).(problem_sort); try discriminate proof_sort; reflexivity.
Qed.

Section Arguments.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations)
 (evidence : template_partial_evidence (Σ := Σ)).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Variable earlier : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence ->
 template_split_value_agreement declarations child.

(** The two retained certificates themselves witness the smaller request.
    No normalization is performed after transporting the right typing. *)
Theorem template_split_retained_argument_agreement Γ Δ a b A B s r nA nB na nb
 (left : C.deep_normal Σ Γ a na A nA s) (right : C.deep_normal Σ Δ b nb B nB r)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (common : ∥ typing Σ Γ b A ∥)
 (smaller : csize left + csize right < comparison_forest_size evidence.1) :
 exists answer, graph body
   (split_compare (trans_local Γ) (trans A) s (trans_local Δ) (trans B) r
     (trans a) (trans b)) (Some answer) /\
   (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv a b A ∥).
Proof.
 pose (typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ left).
 pose (typedR := C.deep_normal_soundness Σ _ _ _ _ _ _ right).
 pose (sortedL := C.deep_type_has_type Σ _ _ _ _
   (C.deep_normal_boundary Σ _ _ _ _ _ _ left)).
 pose (sortedR := C.deep_type_has_type Σ _ _ _ _
   (C.deep_normal_boundary Σ _ _ _ _ _ _ right)).
 pose (request := {| problem_context := Γ; problem_left := a; problem_right := b;
   problem_type := A; problem_sort := s; problem_kind := CompareValue;
   problem_left_typed := sq typedL; problem_right_typed := common;
   problem_type_sorted := sq sortedL |}).
 pose (origin := @Build_view_problem_origin cf Σ request Δ B r
   (sq typedR) (sq sortedR) contexts).
 pose (child := {| origin_request := request; request_origin := origin |}).
 pose (forest := [pack_comparison_certificate left; pack_comparison_certificate right]).
 assert (represented : template_partial_represents (partial_comparison (simulation_value child)) (forest, 0)).
 { split; [|reflexivity].
   exists (pack_comparison_certificate left), (pack_comparison_certificate right).
   split; [reflexivity|]. split.
   - left. exists s, na, nA, left. split; reflexivity.
   - left. exists r, nb, nB, right. split; reflexivity. }
 assert (lower : template_partial_evidence_lt (forest, 0) evidence).
 { left. change (csize left + (csize right + 0) < comparison_forest_size evidence.1). lia. }
 exact (earlier child (forest, 0) eq_refl represented lower).
Qed.

(** [right_common] is obtained from the right argument walk in the left
    declaration's telescope. The earlier accepted arguments relate its
    substitution to the left one; the retained right certificate may still
    have a different own type and context. *)
Theorem template_split_prefix_argument_agreement (wfΣ : wf Σ)
 Γ Δ Ξ values values' (binder : aname) A s a b B r nA nB na nb
 (left : C.deep_normal Σ Γ a na (subst0 values A) nA s)
 (right : C.deep_normal Σ Δ b nb B nB r)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (prefix : ∥ conv_subslet2 (Σ := Σ) Γ values values' Ξ Ξ ∥)
 (domain : ∥ typing Σ (Γ ,,, Ξ) A (tSort s) ∥)
 (right_common : ∥ typing Σ Γ b (subst0 values' A) ∥)
 (smaller : csize left + csize right < comparison_forest_size evidence.1) :
 exists answer, graph body
   (split_compare (trans_local Γ) (trans (subst0 values A)) s
     (trans_local Δ) (trans B) r (trans a) (trans b)) (Some answer) /\
   (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv a b (subst0 values A) ∥) /\
   (answer = true -> ∥ conv_subslet2 (Σ := Σ) Γ (a :: values) (b :: values')
     (Ξ ,, vass binder s A) (Ξ ,, vass binder s A) ∥).
Proof.
 pose proof (common := prefix_right_head (sq wfΣ) prefix domain right_common).
 destruct (template_split_retained_argument_agreement Γ Δ a b _ B s r nA nB na nb
   left right contexts common smaller) as [answer [computed correct]].
 exists answer. split; [exact computed|]. split; [exact correct|]. intro accepted.
 exact (prefix_extend (na := binder) prefix
   (sq (C.deep_normal_soundness Σ _ _ _ _ _ _ left)) right_common (proj1 correct accepted)).
Qed.
End Arguments.

Lemma template_split_argument_relevance {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 Γ Δ a b A B s r nA nB na nb
 (left : C.deep_normal Σ Γ a na A nA s) (right : C.deep_normal Σ Δ b nb B nB r)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥) (common : ∥ typing Σ Γ b A ∥) :
 Sort.is_sprop s = Sort.is_sprop r.
Proof.
 pose (request := {| problem_context := Γ; problem_left := a; problem_right := b;
   problem_type := A; problem_sort := s; problem_kind := CompareValue;
   problem_left_typed := sq (C.deep_normal_soundness Σ _ _ _ _ _ _ left);
   problem_right_typed := common;
   problem_type_sorted := sq (C.deep_type_has_type Σ _ _ _ _
     (C.deep_normal_boundary Σ _ _ _ _ _ _ left)) |}).
 pose (origin := @Build_view_problem_origin cf Σ request Δ B r
   (sq (C.deep_normal_soundness Σ _ _ _ _ _ _ right))
   (sq (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ right))) contexts).
 symmetry. exact (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) origin).
Qed.

Lemma template_split_relevance_sort_injective x y :
 Sort.is_sprop (template_relevance_sort x) = Sort.is_sprop (template_relevance_sort y) -> x = y.
Proof. destruct x, y; cbn; congruence. Qed.

Section PrefixWalk.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (Γ Δ : context)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (evidence : template_partial_evidence (Σ := Σ)).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).
Local Abbreviation conversion := (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A).

Variable earlier : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence ->
 template_split_value_agreement declarations child.

(** The common telescope is used only for the conversion invariant. Runtime
    requests keep both original argument types and both original contexts. *)
Theorem template_split_declared_prefix_agreement tel :
 forall Ξ values values' args args' n m ownTel
 (left : C.deep_args Σ Γ args (subst_telescope values 0 tel) n)
 (right : C.deep_args Σ Δ args' ownTel m) s T r U,
 ∥ conv_subslet2 (Σ := Σ) Γ values values' Ξ Ξ ∥ ->
 ∥ wf_local Σ (Γ ,,, Ξ ,,, List.rev tel) ∥ ->
 ∥ ctx_inst (typing Σ) Γ args' (subst_telescope values' 0 tel) ∥ ->
 template_split_telescope_relevances ownTel ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
   (trans (subst0 values (it_mkProd_or_LetIn (List.rev tel) s T)))
   (trans (it_mkProd_or_LetIn (List.rev ownTel) r U))
   (map trans args) (map trans args')) (Some answer) /\
   (answer = true <-> ∥ cumul_ctx_inst conversion Γ args args' (subst_telescope values 0 tel) ∥) /\
   (All2 (fun a b => template_partial_shortcut (trans a) (trans b) = true) args args' -> answer = true).
Proof.
 induction tel as [|[binder [value|] A sd] tel ih];
   intros Ξ values values' args args' n m ownTel left right s T r U prefix local common relR bounded;
   destruct args as [|a args], args' as [|b args'].
 all: try solve [exists false; split; [constructor|split;
   [split; [discriminate|intros [walk];
      pose proof (All2_length (cumul_ctx_inst_All2 walk)) as lengths; discriminate lengths]
   |intro shortcuts; depelim shortcuts]]].
 all: try solve [exists true; split; [constructor|split;
   [split; [intro accepted; apply sq; apply cumul_ctx_inst_refl; exact (C.normal_derivation_typing Σ _ left)
     |intro converted; reflexivity]
   |intro shortcuts; reflexivity]]].
 - depelim left.
 - destruct (template_split_args_reindex _ _ _ _ _
     (subst_telescope_cons values 0 _ tel) left) as [source sizeL].
   cbn [map_decl] in source. depelim source.
   change (S (csize source) = csize left) in sizeL.
   destruct (template_split_args_reindex _ _ _ _ _
     (eq_sym (subst_app_telescope [subst0 values value] values 0 tel)) source)
     as [tailL tailSizeL].
   assert (tail_bound : csize tailL + csize right <= comparison_forest_size evidence.1).
   { rw tailSizeL. eapply Nat.le_trans; [|exact bounded]. rw -sizeL.
     apply Nat.add_le_mono; [apply Nat.le_succ_diag_r|reflexivity]. }
   destruct (ih (Ξ ,, vdef binder sd value A)
     (subst0 values value :: values) (subst0 values' value :: values')
     (a :: args) (b :: args') _ _ ownTel tailL right s T r U
     (prefix_extend_def (sq wfΣ) prefix (prefix_head_let local))
     (prefix_tail_wf local)
     (ctx_inst_prefix_move (ctx_inst_def_tail (ctx_inst_cons_move common))) relR tail_bound)
     as [answer [continued [sound shortcuts]]].
   exists answer. split.
   + rw template_telescope_product_cons.
     cbn [mkProd_or_LetIn subst0 subst trans].
     apply template_split_arguments_zeta_left.
     rw -(trans_subst _ [subst0 values value] 0).
     rw /subst1 -(subst_app_simpl [subst0 values value] values 0).
     exact continued.
   + split; [|exact shortcuts]. split.
     * intro accepted. apply cumul_ctx_inst_cons_move.
       destruct (cumul_ctx_inst_prefix_move (proj1 sound accepted)) as [walk].
       exact (sq (cumul_ctx_inst_def _ _ binder sd (subst0 values value) (subst0 values A) _ _ _ walk)).
     * intro walk. apply (proj2 sound).
       exact (cumul_ctx_inst_prefix_unmove (cumul_ctx_inst_def_rest (cumul_ctx_inst_cons_unmove walk))).
 - destruct (template_split_args_reindex _ _ _ _ _
     (subst_telescope_cons values 0 _ tel) left) as [source sizeL].
   cbn [map_decl] in source. depelim source.
   change (S (csize source1 + csize source2 + csize source3) = csize left) in sizeL.
   destruct (template_split_declared_argument_view_of declarations universes
     Δ b args' ownTel m right r U relR)
     as [nb sb B tailR UR ny nB ms exposedR relevanceR remainingR argumentR restR smallerR].
   assert (argument_lower : csize source2 + csize argumentR < comparison_forest_size evidence.1).
   { eapply Nat.lt_le_trans; [|exact bounded]. rw -sizeL. lia. }
   destruct (template_split_prefix_argument_agreement declarations evidence earlier wfΣ
     Γ Δ Ξ values values' binder A sd a b B sb _ _ _ _ source2 argumentR
     contexts prefix (prefix_head_sorted local) (ctx_inst_ass_head (ctx_inst_cons_move common))
     argument_lower) as [answer [compared [correct extend]]].
   assert (argument : graph body (split_compare
     (trans_local Γ) (trans (subst0 values A)) (template_relevance_sort binder.(binder_relevance))
     (trans_local Δ) (trans B) (template_relevance_sort nb.(binder_relevance))
     (trans a) (trans b)) (Some answer)).
   { eapply template_split_compare_relevance.
     - symmetry. destruct local as [typed]. exact (prefix_head_relevance typed).
     - symmetry. exact relevanceR.
     - exact compared. }
   assert (names : eqb binder.(binder_relevance) nb.(binder_relevance) = true).
   { assert (same : binder.(binder_relevance) = nb.(binder_relevance)).
     { apply template_split_relevance_sort_injective.
     pose proof (related := template_split_argument_relevance wfΣ hInj hNorm
       Γ Δ a b _ B sd sb _ _ _ _ source2 argumentR contexts
       (prefix_right_head (sq wfΣ) prefix (prefix_head_sorted local)
         (ctx_inst_ass_head (ctx_inst_cons_move common)))).
     rw relevanceR. destruct local as [typed]. rw (prefix_head_relevance typed).
       exact related. }
     rw same ReflectEq.eqb_refl. reflexivity. }
   assert (shortcut_answer : template_partial_shortcut (trans a) (trans b) = true -> answer = true).
   { intro shortcut. exact (template_split_shortcut_answer declarations universes _ _ _ _ _ _ _ _ _ compared shortcut). }
   destruct answer.
   + destruct (template_split_args_reindex _ _ _ _ _
       (eq_sym (subst_app_telescope [a] values 0 tel)) source3) as [tailL tailSizeL].
     assert (tail_bound : csize tailL + csize restR <= comparison_forest_size evidence.1).
     { rw tailSizeL. eapply Nat.le_trans; [|exact bounded]. rw -sizeL.
       change (csize source3 + csize restR <=
         S (csize source1 + csize source2 + csize source3) + csize right). lia. }
     destruct (ih (Ξ ,, vass binder sd A) (a :: values) (b :: values')
       args args' _ _ _ tailL restR s T r (subst [b] #|tailR| UR)
       (extend eq_refl) (prefix_tail_wf local)
       (ctx_inst_prefix_move (ctx_inst_ass_tail (ctx_inst_cons_move common)))
       (template_split_telescope_relevances_subst [b] 0 tailR remainingR) tail_bound)
       as [last [continued [sound shortcuts]]].
     exists last. split.
     * rw template_telescope_product_cons.
       cbn [mkProd_or_LetIn subst0 subst trans map].
       eapply template_split_arguments_cons;
         [apply template_split_whnf_product|exact exposedR|exact names|exact argument|].
       rw -(trans_subst _ [a] 0) -(trans_subst _ [b] 0).
       rw /subst1 -(subst_app_simpl [a] values 0) template_split_subst_products.
       exact continued.
     * split.
       2: { intro all_shortcuts. depelim all_shortcuts. apply shortcuts. assumption. }
       split.
       -- intro accepted. apply cumul_ctx_inst_cons_move.
          destruct (cumul_ctx_inst_prefix_move (proj1 sound accepted)) as [walk].
          destruct (proj1 correct eq_refl) as [converted].
          exact (sq (cumul_ctx_inst_ass _ _ binder sd (subst0 values A) a b _ _ _ converted walk)).
       -- intro walk. apply (proj2 sound).
          exact (cumul_ctx_inst_prefix_unmove (cumul_ctx_inst_ass_rest (cumul_ctx_inst_cons_unmove walk))).
   + exists false. split.
     2: { split.
       - split; [discriminate|]. intro walk. apply (proj2 correct).
         exact (cumul_ctx_inst_ass_component (cumul_ctx_inst_cons_unmove walk)).
       - intro all_shortcuts. depelim all_shortcuts. apply shortcut_answer. assumption. }
     rw template_telescope_product_cons.
     cbn [mkProd_or_LetIn subst0 subst trans map].
     eapply template_split_arguments_cons;
       [apply template_split_whnf_product|exact exposedR|exact names|exact argument|constructor].
Qed.

Corollary template_split_declared_arguments_from_shared_order tel ownTel args args' n m
 (left : C.deep_args Σ Γ args tel n) (right : C.deep_args Σ Δ args' ownTel m)
 s T r U
 (localL : wf_local Σ (Γ ,,, List.rev tel))
 (localR : wf_local Σ (Δ ,,, List.rev ownTel))
 (common : ctx_inst (typing Σ) Γ args' tel)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
 exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
   (trans (it_mkProd_or_LetIn (List.rev tel) s T))
   (trans (it_mkProd_or_LetIn (List.rev ownTel) r U))
   (map trans args) (map trans args')) (Some answer) /\
   (answer = true <-> ∥ cumul_ctx_inst conversion Γ args args' tel ∥) /\
   (All2 (fun a b => template_partial_shortcut (trans a) (trans b) = true) args args' -> answer = true).
Proof.
 destruct (template_split_args_reindex _ _ _ _ _ (eq_sym (subst_telescope_empty 0 tel)) left)
   as [source same_size].
 assert (bound : csize source + csize right <= comparison_forest_size evidence.1).
 { now rw same_size. }
 destruct (template_split_declared_prefix_agreement tel [] [] [] args args' n m ownTel
   source right s T r U conv_subslet2_empty (sq localL) (ctx_inst_empty_move (sq common))
   (template_split_telescope_relevances_typed ownTel Δ localR) bound)
   as [answer [computed [sound shortcuts]]].
 exists answer. split.
 - now rw subst_empty in computed.
 - split; [|exact shortcuts]. split.
   + intro accepted. apply cumul_ctx_inst_empty_move. exact (proj1 sound accepted).
   + intro walk. apply (proj2 sound). exact (cumul_ctx_inst_empty_unmove walk).
Qed.
End PrefixWalk.
