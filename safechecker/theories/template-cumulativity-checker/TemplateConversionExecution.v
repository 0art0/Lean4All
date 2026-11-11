(* Distributed under the terms of the MIT license. *)
(** Local reduction and inference with an independently chosen comparison
    machine. Local requests retain their original step; comparison calls
    are dispatched directly to the chosen machine's split requests. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionVerdicts.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionLocalModel.
Set Default Goal Selector "!".

Definition template_execution_request (q : template_request) : template_split_request :=
 match q with
 | request_compare Γ A s t u => split_compare Γ A s Γ A s t u
 | request_neutral Γ t u => split_neutral Γ Γ t u
 | _ => split_local q
 end.

Section Execution.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (body : forall q, orec template_split_request template_split_response (template_split_response q))
 (local_step : forall q, template_local_request q = true ->
   body (split_local q) = template_split_import (TemplatePartial.step declarations universes q)).
Local Abbreviation exec := (orec_returns body).
Lemma execution_import_bind {X Y} (tree : orec template_request template_response X)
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

Lemma execution_import_bind_inv {X Y} (tree : orec template_request template_response X)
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


Definition template_execution_call (q : template_request) : template_response q -> Prop :=
 match q as query return template_response query -> Prop with
 | request_whnf Γ t => graph body (split_local (request_whnf Γ t))
 | request_infer Γ t => graph body (split_local (request_infer Γ t))
 | request_sort Γ t => graph body (split_local (request_sort Γ t))
 | request_compare Γ A s t u => graph body (split_compare Γ A s Γ A s t u)
 | request_neutral Γ t u => graph body (split_neutral Γ Γ t u)
 end.
Definition template_execution_run (q : template_request) : partial (template_response q) :=
 match q as query return partial (template_response query) with
 | request_whnf Γ t => computational_pfix body (split_local (request_whnf Γ t))
 | request_infer Γ t => computational_pfix body (split_local (request_infer Γ t))
 | request_sort Γ t => computational_pfix body (split_local (request_sort Γ t))
 | request_compare Γ A s t u => computational_pfix body (split_compare Γ A s Γ A s t u)
 | request_neutral Γ t u => computational_pfix body (split_neutral Γ Γ t u)
 end.

Definition template_execution_local_model : template_local_model declarations universes.
Proof.
 refine {| template_local_call := template_execution_call;
   template_local_exec := fun X tree result => @orec_returns _ _ body X (template_split_import tree) result;
   template_local_run := template_execution_run |}.
 - intros q x y first second. destruct q;
     lazymatch type of first with template_execution_call ?query _ =>
       exact (graph_functional body (template_execution_request query) x y first second)
     end.
 - intros X x. constructor.
 - intros X x y. apply orec_returns_ret_inv.
 - intros X q k x y called continued. destruct q; cbn [template_split_import template_execution_request template_execution_call] in *.
   all: econstructor; [exact called|exact continued].
 - intros X q k y execution. destruct q; cbn [template_split_import template_execution_request template_execution_call] in *.
   all: destruct (orec_returns_call_inv body _ _ _ execution) as [x [called continued]];
     exists x; split; [exact called|exact continued].
 - intros. eapply execution_import_bind; eassumption.
 - intros. eapply execution_import_bind_inv; eassumption.
 - intros q result local. destruct q; try discriminate local.
   all: cbn [template_execution_call]; split; intro execution.
   all: first [pose proof (tree := orec_graph_returns body _ _ _ execution);
       rewrite (local_step _ local) in tree; exact tree
     | apply (orec_returns_graph body _); rewrite (local_step _ local); exact execution].
 - intros q witness. destruct q; exact (computational_pfix_graph body _ witness).
 - intros q result ready. destruct q;
     lazymatch type of ready with template_execution_call ?query _ =>
       exact (proj1 (computational_pfix_graph_iff body (template_execution_request query) result) ready)
     end.
Defined.
End Execution.
