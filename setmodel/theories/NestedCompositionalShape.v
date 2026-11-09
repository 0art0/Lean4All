(* Distributed under the terms of the MIT license. *)
(** A structural output theorem for the automatic one-parameter catalog.
    Successful registered actuals produce nullary family fields throughout:
    no closed foreign application or hidden function domain remains. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCompositionalOpening
 NestedFreshMarkers NestedPositivityExpansion NestedGenericPositivity NestedParameterViews NestedGenericActiveRefinement.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Fixpoint nullary_expanded_field f : bool :=
 match f with
 | nef_recursive _ args | nef_active _ _ args => args == []
 | nef_open _ _ args _ children => (#|args| == 1) && forallb nullary_expanded_constructor children
 | _ => false
 end
with nullary_expanded_constructor c : bool :=
 match c with
 | nec_result args => args == []
 | nec_field _ _ _ A B => nullary_expanded_field A && nullary_expanded_constructor B
 end.
Section Shape.
Context {cf : checker_flags} {gc : GuardChecker}
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Definition container_operator_nullary ind u uniform
 (op : certified_container_operator abstracts Σ owner md ind u uniform) : Prop :=
 forall heads actual parameter,
 (forall more depth, incl heads more -> nullary_expanded_field (parameter more depth)) ->
 nullary_expanded_field (cco_run _ _ _ _ _ _ _ op heads actual parameter).
Context (earlier : forall ind u uniform, option (certified_container_operator abstracts Σ owner md ind u uniform)).
Lemma compile_source_recipe_nullary
 (complete : forall ind u uniform op, earlier ind u uniform = Some op -> container_operator_nullary ind u uniform op)
 recipe base marker u actual parameter :
 source_recipe_registered _ Σ owner md earlier recipe ->
 (forall heads depth, incl base heads -> nullary_expanded_field (parameter heads depth)) ->
 forall heads depth, incl base heads ->
 nullary_expanded_field (compile_source_recipe _ Σ owner md earlier recipe heads marker u actual parameter depth).
Proof.
 intros registered parameters. induction recipe as [| |ind ui uniform child IH]; intros heads depth extends; cbn.
 - now apply parameters.
 - reflexivity.
 - cbn in registered. move/andP: registered=> [found child_registered].
   destruct (earlier ind ui uniform) as [op|] eqn:lookup; [|discriminate].
   apply (complete _ _ _ _ lookup). intros more extra growth.
   apply IH; [exact child_registered|]. intros x present. apply growth. now apply extends.
Qed.
Lemma compile_source_constructor_nullary
 (complete : forall ind u uniform op, earlier ind u uniform = Some op -> container_operator_nullary ind u uniform op)
 fields heads marker u actual parameter :
 source_constructor_registered _ Σ owner md earlier fields ->
 (forall more depth, incl heads more -> nullary_expanded_field (parameter more depth)) ->
 forall depth, nullary_expanded_constructor
   (compile_source_constructor _ Σ owner md earlier fields heads marker u actual parameter depth).
Proof.
 intros registered parameters. induction fields as [|field rest IH]; intro depth; cbn; [reflexivity|].
 move/andP: registered=> [first rest_registered]. rw (IH rest_registered) andb_true_r.
 apply (compile_source_recipe_nullary complete _ heads); [exact first|exact parameters|intros x present; exact present].
Qed.
Lemma compositional_operator_nullary
 (complete : forall ind u uniform op, earlier ind u uniform = Some op -> container_operator_nullary ind u uniform op)
 ind u uniform source :
 forallb (source_constructor_registered _ Σ owner md earlier) (cps_templates _ _ _ _ _ _ source) ->
 container_operator_nullary ind u uniform (compositional_operator _ Σ owner md earlier ind u uniform source).
Proof.
 intros registered heads actual parameter parameters.
 change (forallb nullary_expanded_constructor
   (map (fun fields => compile_source_constructor _ Σ owner md earlier fields
     ((specialization_marker Σ.1 owner heads [actual] [],u)::heads)
     (specialization_marker Σ.1 owner heads [actual] []) u actual parameter 0) (cps_templates _ _ _ _ _ _ source))).
 rw forallb_map. apply forallb_forall. intros fields member.
 apply (compile_source_constructor_nullary complete).
 - exact ((proj1 (forallb_forall _ _) registered) fields member).
 - intros more depth extends. apply parameters. intros x present. apply extends. now right.
Qed.
Lemma open_compositional_view_nullary
 (complete : forall ind u uniform op, earlier ind u uniform = Some op -> container_operator_nullary ind u uniform op)
 v base : registered_active_view _ Σ owner md earlier base v -> forall heads shift, incl base heads ->
 nullary_expanded_field (open_compositional_view _ Σ owner md earlier heads shift v).
Proof.
 revert v. fix IH 1. intros v valid heads shift extends.
 destruct v; cbn [registered_active_view open_compositional_view] in valid |- *; try discriminate.
 - destruct args; [|discriminate].
   assert (member : active_headb heads ind u).
   { unfold active_headb. apply existsb_exists. exists (ind,u). split.
     - apply extends. now apply active_headb_spec.
     - change ((ind == ind) && (u == u)). now rw !eqb_refl. }
   cbn. now rw member.
 - destruct actuals as [|actual [|another actuals]]; try discriminate.
   destruct residual; try discriminate. move/andP: valid=> [found child].
   destruct (earlier ind u uniform) as [op|] eqn:lookup; [|discriminate].
   apply (complete _ _ _ _ lookup). intros more depth growth.
   apply IH; [exact child|]. intros x present. apply growth. now apply extends.
Qed.
End Shape.
