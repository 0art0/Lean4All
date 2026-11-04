(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityPathOrder TemplateNestedPositivityReduction.

(** * Fixpoint-free openings

    Inside an opened container the nested checker refuses to unfold a
    fixpoint-headed type ([nested_inspection_reduct]).  The declarative
    relation [nested_positive_argument] allows any [positivity_red] step, so
    the checker is complete only for derivations whose reduction steps under
    an opened container never start from such a type.  The checker also
    opens a container only when its erased boundary is below the boundary of
    the enclosing opening ([nested_bound_admits]).  These predicates state both
    conditions on a derivation, starting from the unbounded root; the
    specification itself is unchanged. *)

Section Fixfree.
Context {cf : checker_flags} (Σ : global_env_ext) (kn : kername) (md : mutual_inductive_body)
 (declarations : Ast.Env.global_declarations).

Definition nested_step_gated (heads : list nesting_head) (t : term) : bool :=
  nested_elimination_head (trans t) && nested_opened kn heads.

Fixpoint nested_reduction_fixfree heads {Γ t u} (r : positivity_reduction Σ Γ t u) : Prop :=
  match r with
  | pos_red_refl _ => True
  | pos_red_step t u v _ rest => nested_step_gated heads t = false /\ nested_reduction_fixfree heads rest
  end.

Fixpoint nested_argument_fixfree (bound : nested_bound) {heads Γ t} (d : nested_positive_argument Σ kn md heads Γ t) : Prop :=
  match d with
  | npa_closed _ _ _ _ | npa_recursive _ _ _ _ _ _ _ _ | npa_head _ _ _ _ _ _ _ => True
  | npa_product _ _ _ _ _ _ _ _ body => nested_argument_fixfree bound body
  | npa_let _ _ _ _ _ _ _ _ body => nested_argument_fixfree bound body
  | npa_up _ _ _ _ _ body => nested_argument_fixfree bound body
  | npa_reduction heads _ _ _ r body =>
    @nested_reduction_fixfree heads _ _ _ r /\ nested_argument_fixfree bound body
  | npa_nested _ _ ind u args _ _ _ _ _ _ _ _ _ _ _ _ _ opened =>
    nested_bound_admits bound (nested_boundary declarations ind u (map trans args)) = true /\
    forall marker h1 h2 h3 h4 h5 h6,
      (fix walk l (a : All _ l) : Prop :=
         match a with
         | All_nil => True
         | All_cons _ _ p rest =>
           nested_container_fixfree (Some (nested_boundary declarations ind u (map trans args))) (snd (projT2 p)) /\ walk _ rest
         end) _ (opened marker h1 h2 h3 h4 h5 h6)
  end
with nested_container_fixfree (bound : nested_bound) {heads Γ marker u t}
    (d : nested_positive_container Σ kn md heads Γ marker u t) : Prop :=
  match d with
  | npc_conclusion _ _ _ _ _ _ => True
  | npc_product _ _ _ _ _ _ _ _ _ domain body =>
    nested_argument_fixfree bound domain /\ nested_container_fixfree bound body
  | npc_let _ _ _ _ _ _ _ _ _ _ body => nested_container_fixfree bound body
  | npc_reduction heads _ _ _ _ _ r body =>
    @nested_reduction_fixfree heads _ _ _ r /\ nested_container_fixfree bound body
  end.

Definition nested_fixfree_argument bound heads Γ t : Prop :=
  exists p : nested_positive_argument Σ kn md heads Γ t, nested_argument_fixfree bound p.
Definition nested_fixfree_container bound heads Γ marker u t : Type :=
  { p : nested_positive_container Σ kn md heads Γ marker u t & nested_container_fixfree bound p }.

Fixpoint nested_outer_fixfree {i Γ t} (d : nested_positive_constructor Σ kn md i Γ t) : Prop :=
  match d with
  | npc_outer_conclusion _ _ => True
  | npc_outer_product _ _ _ _ _ domain body => nested_argument_fixfree None domain /\ nested_outer_fixfree body
  | npc_outer_let _ _ _ _ _ _ body => nested_outer_fixfree body
  end.
Definition nested_fixfree_constructor i Γ t : Type :=
  { p : nested_positive_constructor Σ kn md i Γ t & nested_outer_fixfree p }.

(** The container derivations of an opening, each with its fixpoint-free proof. *)
Lemma nested_fixfree_opening_pack {X} (B : X -> term -> Type) (F : term -> term) bound heads Γ marker u :
  forall l (a : All (fun cd => ∑ abstracted, B cd abstracted *
      nested_positive_container Σ kn md heads Γ marker u (F abstracted)) l),
  (fix walk l (a : All _ l) : Prop :=
     match a with
     | All_nil => True
     | All_cons _ _ p rest => nested_container_fixfree bound (snd (projT2 p)) /\ walk _ rest
     end) l a ->
  All (fun cd => ∑ abstracted, B cd abstracted * nested_fixfree_container bound heads Γ marker u (F abstracted)) l.
Proof.
  intros l a. induction a as [|x l [abstracted [source derivation]] rest ih]; cbn; intro free.
  - constructor.
  - destruct free as [here there]. constructor.
    + exists abstracted. exact (source, (derivation; here)).
    + exact (ih there).
Qed.

(** An ungated step reads the same reduct as the ungated checker. *)
Lemma nested_inspection_reduct_ungated decls heads t :
  nested_step_gated heads t = false ->
  nested_inspection_reduct decls kn heads (trans t) = nested_template_reduct decls (trans t).
Proof. intro g. unfold nested_step_gated in g. unfold nested_inspection_reduct. rewrite g. reflexivity. Qed.

(** Without an opened container the gate never fires. *)
Lemma nested_step_gated_unopened heads t : nested_opened kn heads = false -> nested_step_gated heads t = false.
Proof. intro closed. unfold nested_step_gated. rewrite closed. apply andb_false_r. Qed.

End Fixfree.

Section CFixfree.
Context {cf : checker_flags}
 (cmp : global_env_ext -> context -> conv_pb -> term -> term -> term -> Type)
 (Σ : global_env_ext) (kn : kername) (md : mutual_inductive_body)
 (declarations : Ast.Env.global_declarations).

(** The same conditions on the typed comparison relation. *)
Fixpoint nested_cargument_fixfree (bound : nested_bound) {heads Γ t} (d : comparison_positive_argument cmp Σ kn md heads Γ t) : Prop :=
  match d with
  | cpa_closed _ _ _ _ | cpa_recursive _ _ _ _ _ _ _ _ | cpa_head _ _ _ _ _ _ _ => True
  | cpa_product _ _ _ _ _ _ _ _ body => nested_cargument_fixfree bound body
  | cpa_let _ _ _ _ _ _ _ _ body => nested_cargument_fixfree bound body
  | cpa_up _ _ _ _ _ body => nested_cargument_fixfree bound body
  | cpa_reduction heads _ _ _ r body =>
    @nested_reduction_fixfree Σ kn heads _ _ _ r /\ nested_cargument_fixfree bound body
  | cpa_nested _ _ ind u args _ _ _ _ _ _ _ _ _ _ _ _ _ opened =>
    nested_bound_admits bound (nested_boundary declarations ind u (map trans args)) = true /\
    forall marker h1 h2 h3 h4 h5 h6,
      (fix walk l (a : All _ l) : Prop :=
         match a with
         | All_nil => True
         | All_cons _ _ p rest =>
           nested_ccontainer_fixfree (Some (nested_boundary declarations ind u (map trans args))) (snd (projT2 p)) /\ walk _ rest
         end) _ (opened marker h1 h2 h3 h4 h5 h6)
  end
with nested_ccontainer_fixfree (bound : nested_bound) {heads Γ marker u t}
    (d : comparison_positive_container cmp Σ kn md heads Γ marker u t) : Prop :=
  match d with
  | cpc_conclusion _ _ _ _ _ _ => True
  | cpc_product _ _ _ _ _ _ _ _ _ domain body =>
    nested_cargument_fixfree bound domain /\ nested_ccontainer_fixfree bound body
  | cpc_let _ _ _ _ _ _ _ _ _ _ body => nested_ccontainer_fixfree bound body
  | cpc_reduction heads _ _ _ _ _ r body =>
    @nested_reduction_fixfree Σ kn heads _ _ _ r /\ nested_ccontainer_fixfree bound body
  end.

Definition nested_cfixfree_argument bound heads Γ t : Prop :=
  exists p : comparison_positive_argument cmp Σ kn md heads Γ t, nested_cargument_fixfree bound p.
Definition nested_cfixfree_container bound heads Γ marker u t : Type :=
  { p : comparison_positive_container cmp Σ kn md heads Γ marker u t & nested_ccontainer_fixfree bound p }.

Fixpoint nested_couter_fixfree {i Γ t} (d : comparison_positive_constructor cmp Σ kn md i Γ t) : Prop :=
  match d with
  | cpc_outer_conclusion _ _ => True
  | cpc_outer_product _ _ _ _ _ domain body => nested_cargument_fixfree None domain /\ nested_couter_fixfree body
  | cpc_outer_let _ _ _ _ _ _ body => nested_couter_fixfree body
  end.
Definition nested_cfixfree_constructor i Γ t : Type :=
  { p : comparison_positive_constructor cmp Σ kn md i Γ t & nested_couter_fixfree p }.

(** The container derivations of an opening, each with its fixpoint-free proof. *)
Lemma nested_cfixfree_opening_pack {X} (B : X -> term -> Type) (F : term -> term) bound heads Γ marker u :
  forall l (a : All (fun cd => ∑ abstracted, B cd abstracted *
      comparison_positive_container cmp Σ kn md heads Γ marker u (F abstracted)) l),
  (fix walk l (a : All _ l) : Prop :=
     match a with
     | All_nil => True
     | All_cons _ _ p rest => nested_ccontainer_fixfree bound (snd (projT2 p)) /\ walk _ rest
     end) l a ->
  All (fun cd => ∑ abstracted, B cd abstracted * nested_cfixfree_container bound heads Γ marker u (F abstracted)) l.
Proof.
  intros l a. induction a as [|x l [abstracted [source derivation]] rest ih]; cbn; intro free.
  - constructor.
  - destruct free as [here there]. constructor.
    + exists abstracted. exact (source, (derivation; here)).
    + exact (ih there).
Qed.

End CFixfree.

(** Completeness of the nested positivity checker is stated for blocks
    whose constructors have positivity derivations that never unfold a
    fixpoint inside an opened container. *)
Definition nested_block_fixfree {cf : checker_flags} cmp (Σ : global_env_ext) kn md declarations :=
 forall i body, nth_error md.(ind_bodies) i = Some body ->
  All (fun cd => nested_cfixfree_constructor cmp Σ kn md declarations i [] cd.(cstr_type)) body.(ind_ctors).
