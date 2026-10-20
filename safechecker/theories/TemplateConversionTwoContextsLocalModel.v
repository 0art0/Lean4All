(* Distributed under the terms of the MIT license. *)
(** Interpret local reduction and inference in the two-context checker.
    Comparison effects become diagonal comparisons in the caller's context. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionLocalModel TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 PartialFixpointGraph.
From MetaRocq.Template Require Ast.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
Set Default Goal Selector "!".

Section Model.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).

Definition template_split_local_model : template_local_model declarations universes.
Proof.
 refine {| template_local_call := fun q result => graph body (split_local q) result;
   template_local_exec := fun X tree result => @orec_returns _ _ body X (template_split_import tree) result;
   template_local_run := fun q => template_split_run declarations universes (split_local q) |}.
 - intros q x y first second. exact (graph_functional body (split_local q) x y first second).
 - intros X x. constructor.
 - intros X x y. apply orec_returns_ret_inv.
 - intros X q k x y called continued. destruct q; cbn [template_split_import].
   all: econstructor; [|exact continued].
   + exact called.
   + exact called.
   + exact called.
   + apply template_split_local_compare. exact called.
   + apply template_split_local_neutral. exact called.
 - intros X q k y execution. destruct q; cbn [template_split_import] in execution.
   all: destruct (orec_returns_call_inv body _ _ _ execution) as [x [called continued]];
     exists x; split; [|exact continued].
   + exact called.
   + exact called.
   + exact called.
   + apply template_split_local_compare. exact called.
   + apply template_split_local_neutral. exact called.
 - intros. eapply template_split_import_bind; eassumption.
 - intros. eapply template_split_import_bind_inv; eassumption.
 - intros q result local. destruct q; try discriminate local.
   all: split; intro execution.
   all: first [exact (orec_graph_returns body _ _ _ execution) |
     exact (orec_returns_graph body (split_local _) _ _ execution)].
 - intros q h. apply template_split_run_graph.
 - intros q result ready. apply template_split_graph_value. exact ready.
Defined.
End Model.
