(* Distributed under the terms of the MIT license. *)
(** Selected positivity reduction is deterministic even for untyped symbolic
    fields. The fix-spine guard excludes overlap with application congruence. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICTyping PCUICGlobalEnv PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalFormEquality PCUICNormalSyntax.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Derive Signature for positivity_step.
Section Steps.
Context {cf:checker_flags} (Σ:global_env_ext) (Γ:context).
Lemma positivity_step_head_not_cofix t u :
 positivity_step Σ Γ t u -> head_cofix t=false.
Proof.
 induction 1; unfold head_cofix in *; rw ?head_tapp ?head_mkApps; try reflexivity.
 rw (head_tapp (mk_app_annot na sA sB A B a) f). exact IHX.
Qed.
Lemma positivity_step_not_cofix defs idx args t :
 positivity_step Σ Γ (mkApps (tCoFix defs idx) args) t -> False.
Proof.
 intro step. pose proof(positivity_step_head_not_cofix _ _ step) as absent.
 unfold head_cofix in absent. rw head_mkApps in absent. discriminate.
Qed.
Lemma positivity_constructor_prefix_no_step pre a suffix t :
 is_constructor #|pre| (map aa_arg (pre++a::suffix))=true ->
 positivity_step Σ Γ a.(aa_arg) t -> False.
Proof.
 destruct a as [na sdom scod dom cod argument].
 unfold is_constructor. rw map_app nth_error_app_ge; [now len|].
 replace (#|pre| - #|map aa_arg pre|)%nat with 0 by (len; lia). cbn.
 intros constructor step. pose proof (@step_shape Σ Γ _ _ step) as shape.
 destruct argument; try discriminate constructor; exact shape.
Qed.
Lemma positivity_constructor_prefix_not_up pre a suffix s s' x :
 is_constructor #|pre| (map aa_arg (pre++a::suffix))=true ->
 a.(aa_arg)=tUp s s' x -> False.
Proof.
 unfold is_constructor. rw map_app nth_error_app_ge; [now len|].
 replace (#|pre| - #|map aa_arg pre|)%nat with 0 by (len; lia). cbn.
 intros constructor shape. destruct a as [? ? ? ? ? arg]; cbn in shape; subst arg; discriminate constructor.
Qed.
Ltac positivity_absurd := exfalso;
 match goal with
 | H:positivity_step _ _ (mkApps (tCoFix _ _) _) _ |- _ => eapply positivity_step_not_cofix; exact H
 | H:positivity_step _ _ _ _ |- _ => let shape:=fresh "shape" in pose proof(@step_shape Σ Γ _ _ H) as shape; contradiction
 end.
Ltac fix_congruence_absurd := exfalso;
 match goal with
 | H:mkApps(tFix ?defs ?idx) ?args = tApp _ _ _ _ _ ?f _, E:fix_spine ?f=false |- _ =>
   let F:=fresh in pose proof(fix_spine_fix defs idx args) as F; rw H fix_spine_app E in F; discriminate
 | H:tApp _ _ _ _ _ ?f _ = mkApps(tFix ?defs ?idx) ?args, E:fix_spine ?f=false |- _ =>
   let F:=fresh in pose proof(fix_spine_fix defs idx args) as F; rw -H fix_spine_app E in F; discriminate
 end.
Theorem positivity_step_deterministic t u :
 positivity_step Σ Γ t u -> forall v, positivity_step Σ Γ t v -> u=v.
Proof.
 induction 1; intros v other; depelim other.
 all: try reflexivity.
 all: try head_absurd.
 all: try fix_congruence_absurd.
 all: try positivity_absurd.
 all: try (now f_equal; congruence).
 all: try (now f_equal; eauto).
 all: try (now cofix_spine_inj; f_equal; congruence).
 all: apply mkApps_notApp_inj in H as [heads arguments]; [|reflexivity|reflexivity].
 all: noconf heads.
 - subst args0. assert (fn=fn0) by congruence. now subst fn0.
 - exfalso. subst args. assert(count:narg=#|pre|) by congruence. rw count in e1. exact(positivity_constructor_prefix_no_step _ _ _ _ e1 other).
 - exfalso. subst args. assert(count:narg=#|pre|) by congruence. rw count in e1.
   exact(positivity_constructor_prefix_not_up _ _ _ _ _ _ e1 e5).
 - exfalso. subst args. assert(count:narg0=#|pre|) by congruence. rw count in e4.
   exact(positivity_constructor_prefix_no_step _ _ _ _ e4 X).
 - assert(count:#|pre|=#|pre0|) by congruence.
   apply app_inj_length_l in arguments as [same_pre same_tail]; [|exact count].
   subst pre0. injection same_tail as same_arg same_suffix. subst a0 suffix0.
   now rw (IHX _ other).
 - exfalso. assert(count:#|pre|=#|pre0|) by congruence.
   apply app_inj_length_l in arguments as [same_pre same_tail]; [|exact count].
   subst pre0. injection same_tail as same_arg same_suffix. subst a0 suffix0.
   rw e5 in X. positivity_absurd.
 - exfalso. subst args. assert(count:narg0=#|pre|) by congruence. rw count in e5.
   exact(positivity_constructor_prefix_not_up _ _ _ _ _ _ e5 e2).
 - exfalso. assert(count:#|pre|=#|pre0|) by congruence.
   apply app_inj_length_l in arguments as [same_pre same_tail]; [|exact count].
   subst pre0. injection same_tail as same_arg same_suffix. subst a0 suffix0.
   rw e2 in other. positivity_absurd.
 - assert(count:#|pre|=#|pre0|) by congruence.
   apply app_inj_length_l in arguments as [same_pre same_tail]; [|exact count].
   subst pre0. injection same_tail as same_arg same_suffix. subst a0 suffix0.
   match goal with H: aa_arg a = tUp _ _ _, H': aa_arg a = tUp _ _ _ |- _ => rw H in H'; noconf H' end.
   reflexivity.
Qed.
End Steps.
