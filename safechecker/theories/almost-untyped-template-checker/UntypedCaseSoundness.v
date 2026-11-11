From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** Matches in the one-context checker. [case_step_facts] reads off what an
    accepting run of [case_step] established, as properties of the recursive
    calls ([sound_request]); the assembly into the specification's
    [conv_Case] builds on these facts (TO_REVIEW.md, section 5.4). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedConversionSoundness.
From MetaRocq.Template Require Ast.
From Partial Require Import Util Partial PFix.
Set Default Goal Selector "!".

Section Facts.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Local Abbreviation under := (returns_under declarations universes (sound_request (Σ := Σ) (declarations := declarations))).
Definition accepted Γ' x y : Prop := sound_request (Σ := Σ) (declarations := declarations) (untyped_conv Γ' x y) (Some true).

(** What the branch loop established, branch by branch. *)
Fixpoint branch_facts Γ' ci md id (p : Ast.predicate Ast.term) k (xs ys : list (Ast.branch Ast.term)) : Prop :=
 match xs, ys with
 | [], [] => True
 | x :: xs, y :: ys =>
   Untyped.context_relevances x.(Ast.bcontext) y.(Ast.bcontext) = true /\
   exists cd fields rest, nth_error id.(Ast.Env.ind_ctors) k = Some cd /\
     template_branch_application ci md id p cd k x.(Ast.bcontext) = Some (fields, rest) /\
     accepted (fields ++ Γ') x.(Ast.bbody) y.(Ast.bbody) /\
     branch_facts Γ' ci md id p (S k) xs ys
 | _, _ => False
 end.

Record case_facts Γ' ci (p p' : Ast.predicate Ast.term) c c' brs brs' md id : Prop := {
 facts_inductive : template_inductive declarations ci.(ci_ind) = Some (md, id);
 facts_instance : universes.(template_instance_compare) p.(Ast.puinst) p'.(Ast.puinst) = Some true;
 facts_params : Forall2 (accepted Γ') p.(Ast.pparams) p'.(Ast.pparams);
 facts_indices : match p.(Ast.pinvert), p'.(Ast.pinvert) with
   | Some xs, Some ys => Forall2 (accepted Γ') xs ys
   | None, None => True
   | _, _ => False
   end;
 facts_scrutinee : accepted Γ' c c';
 facts_relevances : Untyped.context_relevances p.(Ast.pcontext) p'.(Ast.pcontext) = true;
 facts_return : exists predctx, template_predicate_context ci md id p = Some predctx /\
   accepted (predctx ++ Γ') p.(Ast.preturn) p'.(Ast.preturn);
 facts_branches : branch_facts Γ' ci md id p 0 brs brs' }.

Lemma case_branches_facts Γ' ci md id p xs : forall k ys,
 under (Untyped.case_branches Γ' ci md id p k xs ys) (Some true) ->
 branch_facts Γ' ci md id p k xs ys.
Proof.
 induction xs as [|x xs ih]; intros k [|y ys] execution; cbn [Untyped.case_branches branch_facts] in execution |- *.
 - exact I.
 - apply under_ret_inv in execution. discriminate execution.
 - apply under_ret_inv in execution. discriminate execution.
 - destruct (Untyped.context_relevances x.(Ast.bcontext) y.(Ast.bcontext)) eqn:relevances;
     [|apply under_ret_inv in execution; discriminate execution].
   split; [reflexivity|].
   destruct (nth_error id.(Ast.Env.ind_ctors) k) as [cd|] eqn:ctor;
     [|apply under_ret_inv in execution; discriminate execution].
   destruct (template_branch_application ci md id p cd k x.(Ast.bcontext)) as [[fields rest]|] eqn:application;
     [|apply under_ret_inv in execution; discriminate execution].
   apply under_and_then_true in execution as [body tail].
   apply under_conv_true in body.
   exists cd, fields, rest. split; [reflexivity|]. split; [exact application|]. split; [exact body|].
   exact (ih _ _ tail).
Qed.

Lemma case_step_facts Γ' ci p p' c c' brs brs' :
 under (Untyped.case_step declarations universes Γ' ci p p' c c' brs brs') (Some true) ->
 exists md id, case_facts Γ' ci p p' c c' brs brs' md id.
Proof.
 intro execution. unfold Untyped.case_step in execution.
 destruct (template_inductive declarations ci.(ci_ind)) as [[md id]|] eqn:found;
   [|apply under_ret_inv in execution; discriminate execution].
 exists md, id.
 apply under_and_then_true in execution as [instance execution]. apply under_ret_inv in instance.
 apply under_and_then_true in execution as [params execution]. apply under_all_conv_true in params.
 apply under_and_then_true in execution as [indices execution].
 apply under_and_then_true in execution as [scrutinee execution]. apply under_conv_true in scrutinee.
 destruct (Untyped.context_relevances p.(Ast.pcontext) p'.(Ast.pcontext)) eqn:relevances;
   [|apply under_ret_inv in execution; discriminate execution].
 destruct (template_predicate_context ci md id p) as [predctx|] eqn:predicate;
   [|apply under_ret_inv in execution; discriminate execution].
 apply under_and_then_true in execution as [returns branches]. apply under_conv_true in returns.
 constructor.
 - exact found.
 - exact instance.
 - exact params.
 - destruct p.(Ast.pinvert) as [xs|]; destruct p'.(Ast.pinvert) as [ys|];
     try (apply under_ret_inv in indices; discriminate indices).
   + apply under_all_conv_true in indices. exact indices.
   + exact I.
 - exact scrutinee.
 - exact relevances.
 - exists predctx. split; [exact predicate|exact returns].
 - exact (case_branches_facts _ _ _ _ _ _ _ _ branches).
Qed.

(** What the match case of the neutral step needs. *)
Definition untyped_case_soundness : Prop :=
 forall Γ' ci p p' c c' brs brs' md id, case_facts Γ' ci p p' c c' brs brs' md id ->
 neutral_sound (Σ := Σ) Γ' (Ast.tCase ci p c brs) (Ast.tCase ci p' c' brs') (Some true).
End Facts.
