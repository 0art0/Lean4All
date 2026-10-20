(* Distributed under the terms of the MIT license. *)
(** Agreement of bare inductive and constructor heads, including the
    structural shortcut and negative universe or declaration comparisons. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionSyntactic TemplateSyntaxEquality TemplateConversionReadiness TemplateConversionPositive TemplateConversionSpine TemplateConversionCase
 TemplateConversionGlobalPositive TemplateConversionTwoContexts
 TemplateConversionTwoContextsGraph TemplateConversionTwoContextsNeutral
 TemplateConversionTwoContextsProgress PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_split_global_shortcut_same h g
 (left : template_global_head h = true) (right : template_global_head g = true)
 (accepted : template_partial_shortcut h g = true) : h = g.
Proof.
 destruct h; try discriminate left; destruct g; try discriminate right.
 all: unfold template_partial_shortcut in accepted.
 all: match type of accepted with context [eqb_template_term ?x ?y] =>
   destruct (eqb_template_term x y) eqn:same end.
 all: try solve [exact (@ReflectEq.eqb_eq Ast.term template_term_reflect _ _ same)].
 all: cbn [template_surface_step] in accepted; try discriminate.
 all: repeat match type of accepted with
   | context [if ?test then _ else _] => destruct test eqn:?; try discriminate
   end.
 all: repeat match goal with H : (if ?test then _ else _) = true |- _ =>
   destruct test eqn:?; try discriminate end.
 all: repeat match goal with H : eqb _ _ = true |- _ => apply ReflectEq.eqb_eq in H end.
 all: subst; reflexivity.
Qed.

Lemma template_split_shortcut_list xs ys :
 lazy_forallb2 template_partial_shortcut xs ys = true ->
 All2 (fun a b => template_partial_shortcut a b = true) xs ys.
Proof.
 induction xs as [|x xs ih] in ys |- *; destruct ys as [|y ys]; cbn; try discriminate.
 - intro accepted. constructor.
 - destruct (template_partial_shortcut x y) eqn:head; [|discriminate].
   intro tail. constructor; [exact head|exact (ih _ tail)].
Qed.

Lemma template_split_global_app_shortcut h g xs ys
 (left : template_global_head h = true) (right : template_global_head g = true)
 (accepted : template_partial_shortcut (Ast.tApp h xs) (Ast.tApp g ys) = true) :
 (h = g) * All2 (fun a b => template_partial_shortcut a b = true) xs ys.
Proof.
 assert (surfaceL : template_surface_step (Ast.tApp h xs) = None).
 { destruct h; try discriminate left; reflexivity. }
 assert (surfaceR : template_surface_step (Ast.tApp g ys) = None).
 { destruct g; try discriminate right; reflexivity. }
 unfold template_partial_shortcut at 1 in accepted. fold template_partial_shortcut in accepted.
 rw surfaceL surfaceR in accepted.
 destruct (eqb_template_term (Ast.tApp h xs) (Ast.tApp g ys)) eqn:identical.
 - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
   injection identical as -> ->. split; [reflexivity|].
   clear surfaceL surfaceR accepted. induction ys as [|y ys ih]; [constructor|].
   constructor; [apply template_partial_shortcut_reflexive|exact ih].
 - destruct (template_partial_shortcut h g) eqn:heads; [|discriminate accepted].
   split.
   + exact (template_split_global_shortcut_same h g left right heads).
   + apply template_split_shortcut_list. exact accepted.
Qed.

Lemma template_split_global_spine_shortcut h g xs ys
 (left : template_global_head h = true) (right : template_global_head g = true)
 (accepted : template_partial_shortcut (Ast.mkApps h xs) (Ast.mkApps g ys) = true) :
 (h = g) * All2 (fun a b => template_partial_shortcut a b = true) xs ys.
Proof.
 destruct xs as [|x xs], ys as [|y ys].
 - split; [exact (template_split_global_shortcut_same h g left right accepted)|constructor].
 - destruct h, g; try discriminate left; try discriminate right; discriminate accepted.
 - destruct h, g; try discriminate left; try discriminate right; discriminate accepted.
 - assert (left_app : Ast.mkApps h (x :: xs) = Ast.tApp h (x :: xs)).
   { destruct h; try discriminate left; reflexivity. }
   assert (right_app : Ast.mkApps g (y :: ys) = Ast.tApp g (y :: ys)).
   { destruct g; try discriminate right; reflexivity. }
   rw left_app right_app in accepted.
   exact (template_split_global_app_shortcut h g _ _ left right accepted).
Qed.

Section Agreement.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.

Theorem template_split_global_head_agreement Γ Δ h g
 (left : template_global_head h = true) (right : template_global_head g = true) :
 exists answer, graph body (split_neutral Γ Δ h g) (Some answer) /\
   (answer = true <-> template_global_head_agree Σ h g).
Proof.
 destruct (template_partial_shortcut h g) eqn:shortcut.
 - exists true. split; [apply template_split_neutral_shortcut; exact shortcut|].
   split; [intro accepted|reflexivity].
   pose proof (template_split_global_shortcut_same h g left right shortcut) as ->.
   apply template_global_head_agree_refl. exact right.
 - destruct h; try discriminate left; destruct g; try discriminate right.
   + destruct (eqb ind ind0) eqn:family.
     * exists (normal_form_eqb Σ (normal_instance u) (normal_instance u0)).
       split.
       -- apply orec_returns_graph.
          match goal with |- orec_returns _ _ ?answer => change (orec_returns body
            (TemplateSplit.neutral_step declarations universes Γ Δ
              (Ast.tInd ind u) (Ast.tInd ind0 u0)) answer) end.
          unfold TemplateSplit.neutral_step. rw shortcut family.
          rw template_constraint_instance_eqb. constructor.
       -- cbn [template_global_head_agree].
          apply ReflectEq.eqb_eq in family. subst ind0.
          split; [intro same; split; [reflexivity|now apply normal_instance_eqb_spec]|].
          intros [_ same]. now apply normal_instance_eqb_spec.
     * exists false. split.
       -- apply orec_returns_graph.
          match goal with |- orec_returns _ _ ?answer => change (orec_returns body
            (TemplateSplit.neutral_step declarations universes Γ Δ
              (Ast.tInd ind u) (Ast.tInd ind0 u0)) answer) end.
          unfold TemplateSplit.neutral_step. rw shortcut family. constructor.
       -- split; [discriminate|]. intros [same _]. subst ind0.
          rw ReflectEq.eqb_refl in family. discriminate.
   + exists false. split.
     * apply orec_returns_graph.
       match goal with |- orec_returns _ _ ?answer => change (orec_returns body
         (TemplateSplit.neutral_step declarations universes Γ Δ
           (Ast.tInd ind u) (Ast.tConstruct ind0 idx u0)) answer) end.
       unfold TemplateSplit.neutral_step. rw shortcut. constructor.
     * split; [discriminate|contradiction].
   + exists false. split.
     * apply orec_returns_graph.
       match goal with |- orec_returns _ _ ?answer => change (orec_returns body
         (TemplateSplit.neutral_step declarations universes Γ Δ
           (Ast.tConstruct ind idx u) (Ast.tInd ind0 u0)) answer) end.
       unfold TemplateSplit.neutral_step. rw shortcut. constructor.
     * split; [discriminate|contradiction].
   + destruct (eqb ind ind0 && Nat.eqb idx idx0) eqn:metadata.
     * exists (normal_form_eqb Σ (normal_instance u) (normal_instance u0)).
       split.
       -- apply orec_returns_graph.
          match goal with |- orec_returns _ _ ?answer => change (orec_returns body
            (TemplateSplit.neutral_step declarations universes Γ Δ
              (Ast.tConstruct ind idx u) (Ast.tConstruct ind0 idx0 u0)) answer) end.
          unfold TemplateSplit.neutral_step. rw shortcut metadata.
          rw template_constraint_instance_eqb. constructor.
       -- cbn [template_global_head_agree].
          apply andb_true_iff in metadata as [family index].
          apply ReflectEq.eqb_eq in family. apply Nat.eqb_eq in index. subst ind0 idx0.
          split; [intro same; split; [reflexivity|split; [reflexivity|now apply normal_instance_eqb_spec]]|].
          intros [_ [_ same]]. now apply normal_instance_eqb_spec.
     * exists false. split.
       -- apply orec_returns_graph.
          match goal with |- orec_returns _ _ ?answer => change (orec_returns body
            (TemplateSplit.neutral_step declarations universes Γ Δ
              (Ast.tConstruct ind idx u) (Ast.tConstruct ind0 idx0 u0)) answer) end.
          unfold TemplateSplit.neutral_step. rw shortcut metadata. constructor.
       -- split; [discriminate|]. intros [family [index _]]. subst ind0 idx0.
          rw ReflectEq.eqb_refl Nat.eqb_refl in metadata. discriminate.
Qed.

Corollary template_split_global_heads_accept Γ Δ h g
 (left : template_global_head h = true) (right : template_global_head g = true)
 (computed : graph body (split_neutral Γ Δ h g) (Some true)) :
 template_global_head_agree Σ h g.
Proof.
 destruct (template_split_global_head_agreement Γ Δ h g left right) as [answer [ready correct]].
 pose proof (graph_functional body (split_neutral Γ Δ h g) _ _ ready computed) as same.
 injection same as ->. exact (proj1 correct eq_refl).
Qed.

(** Compose the head verdict with the dependent argument walk. The shortcut
    certificate is supplied by that same walk's smaller comparisons. *)
Theorem template_split_global_node_agreement Γ Δ h g xs ys (arguments_related : Prop)
 (left : template_global_head h = true) (right : template_global_head g = true)
 (components : template_global_head_agree Σ h g ->
   exists A B answer,
     graph body (split_local (request_infer Γ h)) (Some A) /\
     graph body (split_local (request_infer Δ g)) (Some B) /\
     orec_returns body (TemplateSplit.arguments Γ Δ A B xs ys) (Some answer) /\
     (answer = true <-> arguments_related) /\
     (All2 (fun a b => template_partial_shortcut a b = true) xs ys -> answer = true)) :
 exists answer, graph body (split_neutral Γ Δ (Ast.mkApps h xs) (Ast.mkApps g ys)) (Some answer) /\
   (answer = true <-> template_global_head_agree Σ h g /\ arguments_related).
Proof.
 destruct (template_split_global_head_agreement Γ Δ h g left right) as [head_answer [heads head_correct]].
 destruct head_answer.
 - pose proof (agree := proj1 head_correct eq_refl).
   destruct (components agree) as [A [B [answer [inferredL [inferredR [compared [correct shortcuts]]]]]]].
   exists answer. split.
   + destruct (template_partial_shortcut (Ast.mkApps h xs) (Ast.mkApps g ys)) eqn:shortcut.
     * destruct (template_split_global_spine_shortcut h g xs ys left right shortcut) as [same paired].
       pose proof (shortcuts paired) as ->. apply template_split_neutral_shortcut. exact shortcut.
     * destruct xs as [|x xs], ys as [|y ys].
       -- apply orec_returns_ret_inv in compared. injection compared as <-. exact heads.
       -- apply orec_returns_ret_inv in compared. injection compared as <-.
          destruct h, g; try discriminate left; try discriminate right;
            apply orec_returns_graph; constructor.
       -- apply orec_returns_ret_inv in compared. injection compared as <-.
          destruct h, g; try discriminate left; try discriminate right;
            apply orec_returns_graph; constructor.
       -- assert (appL : Ast.mkApps h (x :: xs) = Ast.tApp h (x :: xs)).
          { destruct h; try discriminate left; reflexivity. }
          assert (appR : Ast.mkApps g (y :: ys) = Ast.tApp g (y :: ys)).
          { destruct g; try discriminate right; reflexivity. }
          rw appL appR in shortcut |- *.
          eapply template_split_application; eassumption.
   + split.
     * intro accepted. exact (conj agree (proj1 correct accepted)).
     * intros [_ converted]. exact (proj2 correct converted).
 - assert (shortcut : template_partial_shortcut (Ast.mkApps h xs) (Ast.mkApps g ys) = false).
   { destruct (template_partial_shortcut _ _) eqn:checked; [|reflexivity].
     destruct (template_split_global_spine_shortcut h g xs ys left right checked) as [same paired].
     subst g. pose proof (proj2 head_correct (template_global_head_agree_refl h left)).
     discriminate. }
   exists false. split.
   + destruct xs as [|x xs], ys as [|y ys].
     * exact heads.
     * destruct h, g; try discriminate left; try discriminate right;
         apply orec_returns_graph; constructor.
     * destruct h, g; try discriminate left; try discriminate right;
         apply orec_returns_graph; constructor.
     * assert (appL : Ast.mkApps h (x :: xs) = Ast.tApp h (x :: xs)).
       { destruct h; try discriminate left; reflexivity. }
       assert (appR : Ast.mkApps g (y :: ys) = Ast.tApp g (y :: ys)).
       { destruct g; try discriminate right; reflexivity. }
       rw appL appR in shortcut |- *.
       apply orec_returns_graph.
       change (orec_returns body (TemplateSplit.neutral_step declarations universes Γ Δ
         (Ast.tApp h (x :: xs)) (Ast.tApp g (y :: ys))) (Some false)).
       unfold TemplateSplit.neutral_step. rw shortcut.
       apply template_split_and_false, template_split_neutral. exact heads.
   + split; [discriminate|]. intros [agree _]. exact (proj2 head_correct agree).
Qed.
End Agreement.
