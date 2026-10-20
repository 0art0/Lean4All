(* Distributed under the terms of the MIT license. *)
(** Neutral comparison accepts convertible heads and rejects absence of
    declarative head agreement. Its two contexts remain independent. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICDeepNormal PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionPartialOrder TemplateConversionSpine TemplateConversionSyntactic
 TemplateSyntaxEquality TemplateConversionCase PCUICConversionCongruence PCUICCertifiedComparisonOrder PCUICSafeConversionView
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsNeutral TemplateConversionTwoContextsProgress PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_split_neutral_agreement {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) Γ Δ t u : Prop :=
 ∥ conv_ctx Σ Γ Δ ∥ ->
 exists answer, graph (TemplateSplit.step declarations (template_constraint_universes Σ))
   (split_neutral (trans_local Γ) (trans_local Δ) (trans t) (trans u)) (Some answer) /\
   (answer = true -> template_heterogeneous_conversion Σ Γ t u) /\
   (answer = false -> ∥ declarative_neutral_agree Σ Γ t u ∥ -> False).

Lemma template_split_projection_shortcut_components p q c d
 (accepted : template_partial_shortcut (Ast.tProj p c) (Ast.tProj q d) = true) :
 p = q /\ template_partial_shortcut c d = true.
Proof.
 change ((if eqb_template_term (Ast.tProj p c) (Ast.tProj q d) then true else
   if eqb p q then template_partial_shortcut c d else false) = true) in accepted.
 destruct (eqb_template_term (Ast.tProj p c) (Ast.tProj q d)) eqn:same.
 - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same.
   injection same as -> ->. split; [reflexivity|apply template_partial_shortcut_reflexive].
 - destruct (eqb p q) eqn:projections; [|discriminate accepted].
   split; [exact (ReflectEq.eqb_eq _ _ projections)|exact accepted].
Qed.

Definition template_split_atomic_neutral_tag (t : term) : option nat :=
 match t with tRel _ => Some 0 | tConst _ _ => Some 1 | tProj _ _ _ _ _ => Some 2 | _ => None end.

Section Agreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplateSplit.step declarations universes.

Theorem template_split_atomic_neutral_mismatch Γ Δ t u i j
 (left_tag : template_split_atomic_neutral_tag t = Some i)
 (right_tag : template_split_atomic_neutral_tag u = Some j)
 (different : i <> j) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 destruct t; try discriminate left_tag; destruct u; try discriminate right_tag.
 all: inversion left_tag; inversion right_tag; subst i j; try contradiction.
 all: intro contexts; exists false; split.
 all: try solve [apply (orec_returns_graph body (split_neutral _ _ _ _)); constructor].
 all: split; [discriminate|]; intros no [agrees]; depelim agrees.
Qed.

Theorem template_split_relative_agreement Γ Δ i j :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ (tRel i) (tRel j).
Proof.
 intro contexts. exists (Nat.eqb i j). split.
 - apply (orec_returns_graph body (split_neutral _ _ _ _)).
   change (orec_returns body (TemplateSplit.neutral_step declarations universes
     (trans_local Γ) (trans_local Δ) (Ast.tRel i) (Ast.tRel j)) (Some (Nat.eqb i j))).
   unfold TemplateSplit.neutral_step.
   cbn [template_partial_shortcut eqb_template_term template_surface_step].
   destruct (eqb i j) eqn:same.
   + apply ReflectEq.eqb_eq in same. subst j. rw Nat.eqb_refl. constructor.
   + constructor.
 - split.
   + intro equal. apply Nat.eqb_eq in equal. subst j. intros A B left right.
     apply sq. apply cumul_Refl. exact left.
   + intros distinct [agrees]. depelim agrees. rw Nat.eqb_refl in distinct. discriminate.
Qed.

Lemma template_split_constant_shortcut_same c u d v
 (accepted : template_partial_shortcut (Ast.tConst c u) (Ast.tConst d v) = true) :
 c = d /\ u = v.
Proof.
 unfold template_partial_shortcut in accepted.
 destruct (eqb_template_term (Ast.tConst c u) (Ast.tConst d v)) eqn:same.
 - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same.
   injection same as -> ->. split; reflexivity.
 - cbn [template_surface_step] in accepted.
   destruct (eqb c d) eqn:names; [|discriminate accepted].
   split; [exact (ReflectEq.eqb_eq _ _ names)|exact (ReflectEq.eqb_eq _ _ accepted)].
Qed.

Theorem template_split_constant_agreement Γ Δ c u d v :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ (tConst c u) (tConst d v).
Proof.
 intro contexts.
 destruct (template_partial_shortcut (Ast.tConst c u) (Ast.tConst d v)) eqn:shortcut.
 - destruct (template_split_constant_shortcut_same _ _ _ _ shortcut) as [-> ->].
   exists true. split; [apply template_split_neutral_shortcut; exact shortcut|].
   split; [intro yes|discriminate]. intros A B left right.
   apply sq. apply cumul_Refl. exact left.
 - destruct (eqb c d) eqn:names.
   + apply ReflectEq.eqb_eq in names. subst d.
     exists (normal_form_eqb Σ (normal_instance u) (normal_instance v)). split.
     * apply (orec_returns_graph body (split_neutral _ _ _ _)).
       change (orec_returns body (TemplateSplit.neutral_step declarations universes
         (trans_local Γ) (trans_local Δ) (Ast.tConst c u) (Ast.tConst c v))
         (Some (normal_form_eqb Σ (normal_instance u) (normal_instance v)))).
       unfold TemplateSplit.neutral_step. rw shortcut ReflectEq.eqb_refl template_constraint_instance_eqb.
       constructor.
     * split.
       -- intro same. apply normal_instance_eqb_spec in same. intros A B left right.
          destruct (inversion_tConst (wfΣ := wfΣ) left) as [decl [local [declared consistent]]].
          destruct (const_node_data (sq wfΣ) declared (sq right)) as [[_ consistent']].
          apply sq. eapply (conversion_retype wfΣ); [|exact left].
          eapply cumul_Const; [exact local|exact declared|exact consistent|exact consistent'|exact same].
       -- intros no [agrees]. depelim agrees.
          assert (yes : normal_form_eqb Σ (normal_instance u) (normal_instance v) = true).
          { apply normal_instance_eqb_spec. assumption. }
          rw yes in no. discriminate.
   + exists false. split.
     * apply (orec_returns_graph body (split_neutral _ _ _ _)).
       change (orec_returns body (TemplateSplit.neutral_step declarations universes
         (trans_local Γ) (trans_local Δ) (Ast.tConst c u) (Ast.tConst d v)) (Some false)).
       unfold TemplateSplit.neutral_step. rw shortcut names. constructor.
     * split; [discriminate|]. intros no [agrees]. depelim agrees.
       rw ReflectEq.eqb_refl in names. discriminate.
Qed.

Theorem template_split_projection_agreement Γ Δ p q inst inst' pars pars' s r c d
 (continued : template_split_neutral_agreement (Σ := Σ) declarations Γ Δ c d) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ
   (tProj p inst pars s c) (tProj q inst' pars' r d).
Proof.
 intro contexts.
 destruct (template_partial_shortcut (Ast.tProj p (trans c)) (Ast.tProj q (trans d))) eqn:shortcut.
 - destruct (template_split_projection_shortcut_components _ _ _ _ shortcut) as [-> scrutinees].
   destruct (continued contexts) as [answer [computed [positive negative]]].
   pose proof (accepted := template_split_neutral_shortcut declarations universes
     (trans_local Γ) (trans_local Δ) _ _ scrutinees).
   pose proof (same := graph_functional body (split_neutral _ _ _ _) _ _ computed accepted).
   injection same as ->. exists true. split.
   + apply template_split_neutral_shortcut. exact shortcut.
   + split; [intro yes|discriminate].
     exact (template_projection_heterogeneous_conversion wfΣ hInj (positive eq_refl)).
 - destruct (eqb p q) eqn:projections.
   + apply ReflectEq.eqb_eq in projections. subst q.
     destruct (continued contexts) as [answer [computed [positive negative]]].
     exists answer. split.
     * apply template_split_projection; [exact shortcut|apply ReflectEq.eqb_refl|exact computed].
     * split.
       -- intro yes. exact (template_projection_heterogeneous_conversion wfΣ hInj (positive yes)).
       -- intros no [agrees]. apply (negative no). apply sq.
          exact (declarative_neutral_proj_head_agreement agrees).
   + exists false. split.
     * apply (orec_returns_graph body (split_neutral _ _ _ _)).
       change (orec_returns body (TemplateSplit.neutral_step declarations universes
         (trans_local Γ) (trans_local Δ) (Ast.tProj p (trans c)) (Ast.tProj q (trans d))) (Some false)).
       unfold TemplateSplit.neutral_step. rw shortcut projections. constructor.
     * split; [discriminate|]. intros no [agrees]. depelim agrees.
       rw ReflectEq.eqb_refl in projections. discriminate.
Qed.

Theorem template_split_retained_projection_agreement Γ Δ p q inst inst' pars pars' s r c d evidence
 (represented : template_partial_represents (Σ := Σ)
   (partial_neutral_between Γ Δ (tProj p inst pars s c) (tProj q inst' pars' r d)) evidence)
 (earlier : forall Ξ Ω t u residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω t u) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω t u) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ
   (tProj p inst pars s c) (tProj q inst' pars' r d).
Proof.
 apply template_split_projection_agreement.
 assert (supported : ∥ {forest & template_partial_neutral_between_represents (Σ := Σ) Γ Δ
   (tProj p inst pars s c) (tProj q inst' pars' r d) forest} ∥).
 { apply sq. exists evidence.1. exact (proj1 represented). }
 destruct (template_partial_neutral_between_projection_lower Γ Δ p inst pars s c q inst' pars' r d supported)
   as [_ select].
 destruct (select evidence represented) as [residual [selected smaller]].
 exact (earlier Γ Δ c d residual selected smaller).
Qed.
End Agreement.
