(* Distributed under the terms of the MIT license. *)
(** Finite expansion of generic certificates. The same tree representation is
    used for copy numbering, but child constructors retain residual parameter
    telescopes and their evidence uses the generic opening rule. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedGenericPositivity.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Expansion.
Context {cf : checker_flags} {gc : GuardChecker}
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).

Inductive generic_field_expansion_using : list nesting_head -> context -> term -> nested_expanded_field -> Type :=
| gfe_closed heads Γ t : no_block_occ owner Γ t -> generic_field_expansion_using heads Γ t (nef_closed t)
| gfe_recursive heads Γ i args body :
 nth_error md.(ind_bodies) i = Some body -> #|args| = ind_realargs body -> All (no_block_occ owner Γ) args ->
 generic_field_expansion_using heads Γ (tInd (mkInd owner i) (abstract_ind_instance md) args) (nef_recursive i args)
| gfe_active heads Γ ind u args : In (ind,u) heads -> All (no_block_occ owner Γ) args ->
 generic_field_expansion_using heads Γ (tInd ind u args) (nef_active ind u args)
| gfe_product heads Γ na sA sB A B selected : no_block_occ owner Γ A ->
 generic_field_expansion_using heads (vass na sA A :: Γ) B selected ->
 generic_field_expansion_using heads Γ (tProd na sA sB A B) (nef_product na sA sB A selected)
| gfe_let heads Γ na s b A B T selected : generic_field_expansion_using heads Γ (subst [b] 0 B) selected ->
 generic_field_expansion_using heads Γ (tLetIn na s b A B T) selected
| gfe_reduction heads Γ t reduct selected : positivity_red Σ Γ t reduct ->
 generic_field_expansion_using heads Γ reduct selected -> generic_field_expansion_using heads Γ t selected
| gfe_open heads Γ ind u args container body nrec marker children :
 declared_inductive Σ ind container body -> container.(ind_bodies) = [body] ->
 nested_indices_nonrecursive owner u container.(ind_params) (firstn container.(ind_npars) args) body ->
 ind.(inductive_ind) = 0 -> ind.(inductive_mind) <> owner ->
 container.(ind_npars) = context_assumptions container.(ind_params) -> nrec <= container.(ind_npars) ->
 #|args| = ind_realargs body -> All (no_block_occ owner Γ) (skipn nrec args) ->
 closedn #|Γ| (tInd ind u args) ->
 lookup_env Σ.1 marker.(inductive_mind) = None -> marker.(inductive_mind) <> owner ->
 All (fun h => marker.(inductive_mind) <> h.1.(inductive_mind)) heads ->
 All (no_ind_occ marker.(inductive_mind)) args ->
 All2 (fun cd child => ∑ abstracted,
    abstracts Σ ind marker container body cd nrec abstracted *
    generic_container_expansion_using ((marker,u)::heads) Γ marker u
      (nested_generic_constructor_instance u nrec args container body abstracted) child)
    body.(ind_ctors) children -> marker.(inductive_ind) = 0 ->
 generic_field_expansion_using heads Γ (tInd ind u args) (nef_open ind u args marker children)
| gfe_up heads Γ s s' A selected : generic_field_expansion_using heads Γ A selected ->
 generic_field_expansion_using heads Γ (tUp s s' A) (nef_up s s' selected)
| gfe_upA heads Γ T s' f selected : generic_field_expansion_using heads Γ f selected ->
 generic_field_expansion_using heads Γ (tUpA T s' f) (nef_upA T s' selected)
with generic_container_expansion_using : list nesting_head -> context -> inductive -> Instance.t -> term -> nested_expanded_constructor -> Type :=
| gce_result heads Γ marker u args : All (no_block_occ owner Γ) args ->
 generic_container_expansion_using heads Γ marker u (tInd marker u args) (nec_result args)
| gce_field heads Γ marker u na sA sB A B field rest :
 generic_field_expansion_using heads Γ A field ->
 generic_container_expansion_using heads (vass na sA A :: Γ) marker u B rest ->
 generic_container_expansion_using heads Γ marker u (tProd na sA sB A B) (nec_field na sA sB field rest)
| gce_let heads Γ marker u na s b A B T selected :
 generic_container_expansion_using heads Γ marker u (subst [b] 0 B) selected ->
 generic_container_expansion_using heads Γ marker u (tLetIn na s b A B T) selected
| gce_reduction heads Γ marker u t reduct selected : positivity_red Σ Γ t reduct ->
 generic_container_expansion_using heads Γ marker u reduct selected ->
 generic_container_expansion_using heads Γ marker u t selected.

Fixpoint generic_expand_argument_using heads Γ t
 (positive : generic_positive_argument_using abstracts Σ owner md heads Γ t) {struct positive} :
 ∑ selected, generic_field_expansion_using heads Γ t selected
with generic_expand_container_using heads Γ marker u t
 (positive : generic_positive_container_using abstracts Σ owner md heads Γ marker u t) {struct positive} :
 ∑ selected, generic_container_expansion_using heads Γ marker u t selected.
Proof.
 - destruct positive as [heads Γ t absent | heads Γ args ind body count absent current |
     heads Γ na sA sB A B absent codomain | heads Γ na s b A B T rest |
     heads Γ t reduct reduced rest | heads Γ ind u args active absent |
     heads Γ ind u args container body nrec selected declared single independent zero foreign parameters prefix count absent closed missing different head_fresh args_fresh constructors |
     heads Γ s s' A rest | heads Γ T s' f rest].
   + exists (nef_closed t). now constructor.
   + destruct current as [same found]. destruct ind as [name i]; cbn in same,found. subst name.
     exists (nef_recursive i args). econstructor; eassumption.
   + destruct (generic_expand_argument_using _ _ _ codomain) as [selected checked].
     exists (nef_product na sA sB A selected). now constructor.
   + destruct (generic_expand_argument_using _ _ _ rest) as [selected checked]. exists selected. now apply gfe_let.
   + destruct (generic_expand_argument_using _ _ _ rest) as [selected checked]. exists selected. eapply gfe_reduction; eassumption.
   + exists (nef_active ind u args). now constructor.
   + pose (marker := mkInd selected 0).
     assert (expanded : ∑ children, All2 (fun cd child => ∑ abstracted,
       abstracts Σ ind marker container body cd nrec abstracted *
       generic_container_expansion_using ((marker,u)::heads) Γ marker u
        (nested_generic_constructor_instance u nrec args container body abstracted) child) body.(ind_ctors) children).
     { revert constructors. generalize body.(ind_ctors). fix fields 2. intros cds checked.
       destruct checked as [|cd cds payload rest].
       - exists []. constructor.
       - destruct payload as [abstracted [abstraction positive]].
         destruct (generic_expand_container_using _ _ _ _ _ positive) as [child evidence].
         destruct (fields cds rest) as [children tail]. exists (child::children). constructor; [|exact tail].
         exists abstracted. split; assumption. }
     destruct expanded as [children checked]. exists (nef_open ind u args marker children).
     eapply gfe_open; try eassumption; reflexivity.
   + destruct (generic_expand_argument_using _ _ _ rest) as [selected checked]. exists (nef_up s s' selected). now apply gfe_up.
   + destruct (generic_expand_argument_using _ _ _ rest) as [selected checked]. exists (nef_upA T s' selected). now apply gfe_upA.
 - destruct positive as [heads Γ marker u args absent |
     heads Γ marker u na sA sB A B domain codomain | heads Γ marker u na s b A B T rest |
     heads Γ marker u t reduct reduced rest].
   + exists (nec_result args). now constructor.
   + destruct (generic_expand_argument_using _ _ _ domain) as [field field_ok].
     destruct (generic_expand_container_using _ _ _ _ _ codomain) as [rest rest_ok].
     exists (nec_field na sA sB field rest). now constructor.
   + destruct (generic_expand_container_using _ _ _ _ _ rest) as [selected checked]. exists selected. now apply gce_let.
   + destruct (generic_expand_container_using _ _ _ _ _ rest) as [selected checked]. exists selected. eapply gce_reduction; eassumption.
Defined.

Theorem generic_expand_constructor_using result Γ t :
 generic_positive_constructor_using abstracts Σ owner md result Γ t ->
 ∑ selected, generic_container_expansion_using [] Γ (mkInd owner result) (abstract_ind_instance md) t selected.
Proof.
 induction 1.
 - exists (nec_result args). now constructor.
 - destruct (generic_expand_argument_using _ _ _ g) as [field field_ok].
   destruct IHX as [rest rest_ok]. exists (nec_field na sA sB field rest). now constructor.
 - destruct IHX as [rest rest_ok]. exists rest. now apply gce_let.
Defined.
Definition generic_block_positive_using :=
 Alli (fun result body => All (fun cd => generic_positive_constructor_using abstracts Σ owner md result [] cd.(cstr_type))
   body.(ind_ctors)) 0 md.(ind_bodies).

Theorem generic_expand_block_using : generic_block_positive_using ->
 Alli (fun result body => All (fun cd => ∑ selected,
  generic_container_expansion_using [] [] (mkInd owner result) (abstract_ind_instance md) cd.(cstr_type) selected)
  body.(ind_ctors)) 0 md.(ind_bodies).
Proof.
 intro checked. eapply Alli_impl; [exact checked|].
 intros result body constructors.
 induction constructors as [|cd cds positive rest IH]; constructor; [|exact IH].
 now apply generic_expand_constructor_using.
Defined.
End Expansion.

Definition generic_field_expansion :=
 generic_field_expansion_using generic_reduction_abstraction.

Definition generic_container_expansion :=
 generic_container_expansion_using generic_reduction_abstraction.

Definition generic_expand_argument :=
 generic_expand_argument_using generic_reduction_abstraction.

Definition generic_expand_container :=
 generic_expand_container_using generic_reduction_abstraction.

Definition generic_expand_constructor :=
 generic_expand_constructor_using generic_reduction_abstraction.

Definition generic_block_positive :=
 generic_block_positive_using generic_reduction_abstraction.

Definition generic_expand_block :=
 generic_expand_block_using generic_reduction_abstraction.

Definition typed_generic_field_expansion {cf : checker_flags} {gc : GuardChecker} :=
 generic_field_expansion_using generic_comparison_abstraction.

Definition typed_generic_container_expansion {cf : checker_flags} {gc : GuardChecker} :=
 generic_container_expansion_using generic_comparison_abstraction.

Definition typed_generic_expand_argument {cf : checker_flags} {gc : GuardChecker} :=
 generic_expand_argument_using generic_comparison_abstraction.

Definition typed_generic_expand_container {cf : checker_flags} {gc : GuardChecker} :=
 generic_expand_container_using generic_comparison_abstraction.

Definition typed_generic_expand_constructor {cf : checker_flags} {gc : GuardChecker} :=
 generic_expand_constructor_using generic_comparison_abstraction.

Definition typed_generic_block_positive {cf : checker_flags} {gc : GuardChecker} :=
 generic_block_positive_using generic_comparison_abstraction.

Definition typed_generic_expand_block {cf : checker_flags} {gc : GuardChecker} :=
 generic_expand_block_using generic_comparison_abstraction.
