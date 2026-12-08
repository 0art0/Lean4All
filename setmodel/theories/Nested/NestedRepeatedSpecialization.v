(* Distributed under the terms of the MIT license. *)
(** PLDI 2026, section 3.1: specialization removes one layer of nesting.
    Revisit specialized constructor views before numbering. Newly opened
    children are processed on the next pass, so each pass is structurally
    recursive. Source evidence records the chosen uniform count; it is never
    recomputed from an apparently larger uniform prefix. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedGenericPositivity
 NestedGenericExpansion NestedGenericActiveRefinement NestedGenericNumbering NestedExpansionNumbering.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
#[local] Arguments existT {A P}.
Local Open Scope type_scope.
Section Specialize.
Context {cf : checker_flags} {gc : GuardChecker}
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).

(** The provider inspects checked source views. Its result must justify the
    replacement for this exact source and lexical context. Returning a closed
    leaf is permitted, but is not a claim that all nesting has been removed. *)
Record generic_reopening := {
 reopening_view : list nesting_head -> term -> nested_expanded_field;
 reopening_checked : forall heads Γ t, no_block_occ owner Γ t ->
   generic_field_expansion_using abstracts Σ owner md heads Γ t (reopening_view heads t)
}.
Context (reopen : generic_reopening).
Fixpoint respecialize_field heads f :=
 match f with
 | nef_closed t => reopening_view reopen heads t
 | nef_recursive i args => nef_recursive i args
 | nef_active ind u args => nef_active ind u args
 | nef_product na sA sB A B => nef_product na sA sB A (respecialize_field heads B)
 | nef_open ind u args marker children => nef_open ind u args marker
     (map (respecialize_constructor ((marker,u)::heads)) children)
 | nef_up s s' B => nef_up s s' (respecialize_field heads B)
 | nef_upA T s' B => nef_upA T s' (respecialize_field heads B)
 end
with respecialize_constructor heads c :=
 match c with
 | nec_result args => nec_result args
 | nec_field na sA sB A B => nec_field na sA sB
     (respecialize_field heads A) (respecialize_constructor heads B)
 end.

Fixpoint generic_respecialize_field heads Γ t f
 (checked : generic_field_expansion_using abstracts Σ owner md heads Γ t f) {struct checked} :
 generic_field_expansion_using abstracts Σ owner md heads Γ t (respecialize_field heads f)
with generic_respecialize_constructor heads Γ marker u t c
 (checked : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) {struct checked} :
 generic_container_expansion_using abstracts Σ owner md heads Γ marker u t (respecialize_constructor heads c).
Proof.
 - destruct checked as [heads Γ t absent |heads Γ i args body found count absent |
    heads Γ ind u args member absent |heads Γ na sA sB A B f absent checked |
    heads Γ na s b A B T f checked |heads Γ t reduct f reduced checked |
    heads Γ ind u args container body nrec marker children declared single independent zero foreign parameters prefix count absent closed missing different fresh_heads fresh_args children_ok marker_zero |
    heads Γ s s' A f checked |heads Γ T s' A f checked].
   + exact (reopening_checked reopen heads Γ t absent).
   + eapply gfe_recursive; eassumption.
   + eapply gfe_active; eassumption.
   + cbn. apply gfe_product; [exact absent|]. exact (generic_respecialize_field _ _ _ _ checked).
   + apply gfe_let. exact (generic_respecialize_field _ _ _ _ checked).
   + eapply gfe_reduction; [exact reduced|]. exact (generic_respecialize_field _ _ _ _ checked).
   + assert (new_children : All2 (fun cd child => ∑ abstracted,
       abstracts Σ ind marker container body cd nrec abstracted *
       generic_container_expansion_using abstracts Σ owner md ((marker,u)::heads) Γ marker u
         (nested_generic_constructor_instance u nrec args container body abstracted) child)
       body.(ind_ctors) (map (respecialize_constructor ((marker,u)::heads)) children)).
     { revert children children_ok. generalize body.(ind_ctors). fix loop 3.
       intros cds cs evidence. destruct evidence as [|cd child cds cs [abstracted [abstraction expanded]] tail].
       - constructor.
       - constructor; [|exact (loop _ _ tail)]. exists abstracted. split; [exact abstraction|].
         exact (generic_respecialize_constructor _ _ _ _ _ _ expanded). }
     eapply gfe_open; eassumption.
   + cbn. apply gfe_up. exact (generic_respecialize_field _ _ _ _ checked).
   + cbn. apply gfe_upA. exact (generic_respecialize_field _ _ _ _ checked).
 - destruct checked as [heads Γ marker u args absent |
    heads Γ marker u na sA sB A B field rest field_ok rest_ok |
    heads Γ marker u na s b A B T c checked |heads Γ marker u t reduct c reduced checked].
   + now apply gce_result.
   + apply gce_field.
     * exact (generic_respecialize_field _ _ _ _ field_ok).
     * exact (generic_respecialize_constructor _ _ _ _ _ _ rest_ok).
   + apply gce_let. exact (generic_respecialize_constructor _ _ _ _ _ _ checked).
   + eapply gce_reduction; [exact reduced|]. exact (generic_respecialize_constructor _ _ _ _ _ _ checked).
Defined.

(** A finite schedule of source-preserving passes. This does not assert a
    universal bound on the number of passes needed for arbitrary declarations. *)
Fixpoint generic_specialize_passes passes heads Γ marker u t
 (input : ∑ c, generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) :=
 match passes with
 | 0 => input
 | S n => generic_specialize_passes n heads Γ marker u t
     (existT (respecialize_constructor heads input.π1) (generic_respecialize_constructor heads Γ marker u t input.π1 input.π2))
 end.
End Specialize.

(** Detect the particular loss of structure addressed here: no constant leaf,
    product domain, direct-call argument or result index hides an active name.
    Opening arguments are represented by their specialized children. This
    inspection does not validate residual arguments or capture admissibility. *)
Fixpoint nested_active_field_exposed heads f : bool :=
 match f with
 | nef_closed t => active_absent heads t
 | nef_recursive _ args | nef_active _ _ args => forallb (active_absent heads) args
 | nef_product _ _ _ A B => active_absent heads A && nested_active_field_exposed heads B
 | nef_open _ u _ marker children => forallb (nested_active_constructor_exposed ((marker,u)::heads)) children
 | nef_up _ _ B => nested_active_field_exposed heads B
 | nef_upA _ _ B => nested_active_field_exposed heads B
 end
with nested_active_constructor_exposed heads c : bool :=
 match c with
 | nec_result args => forallb (active_absent heads) args
 | nec_field _ _ _ A B => nested_active_field_exposed heads A && nested_active_constructor_exposed heads B
 end.

Section Block.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body)
 (reopen : generic_reopening generic_reduction_abstraction Σ owner md).
Definition generic_specialized_block_sources (passes : nat) (checked : generic_block_positive Σ owner md) :
 All (fun source => ∑ c, generic_container_expansion Σ owner md [] []
   (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
   (nested_block_constructor_sources md).
Proof.
 pose proof (generic_block_expanded_sources Σ owner md checked) as sources.
 induction sources as [|source sources [c evidence] tail IH]; constructor; [|exact IH].
 exact (generic_specialize_passes _ Σ owner md reopen passes [] []
   (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) (existT c evidence)).
Defined.
Theorem generic_number_specialized_block (passes : nat) : generic_block_positive Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => generic_container_expansion Σ owner md [] []
     (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
     (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered)%type.
Proof.
 intro checked. apply generic_number_expanded_sources.
 exact (generic_specialized_block_sources passes checked).
Defined.
End Block.
