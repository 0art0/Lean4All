(* Distributed under the terms of the MIT license. *)
(** Source-certified unary wrappers provide a first executable consumer of
    structured parameter views. Unlike repeated raw-term passes, opening
    recurses on the retained actual view. Termination is structural and needs
    neither a caller-supplied pass count nor disabled guard checking.
    Arbitrary recursive container schemas are not covered by this interface. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedParameterViews NestedRepeatedSpecialization
 NestedFreshMarkers NestedGenericPositivity NestedGenericExpansion NestedGenericActiveRefinement NestedPositivityExpansion.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Opening.
Context {cf : checker_flags} {gc : GuardChecker}
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).

Record unary_parameter_source (ind : inductive) (u : Instance.t) (uniform : nat) := {
 ups_container : mutual_inductive_body;
 ups_body : one_inductive_body;
 ups_constructor : constructor_body;
 ups_name : aname;
 ups_sort : sort;
 ups_result_sort : sort;
 ups_declared : declared_inductive Σ ind ups_container ups_body;
 ups_single : ups_container.(ind_bodies) = [ups_body];
 ups_constructors : ups_body.(ind_ctors) = [ups_constructor];
 ups_index : ind.(inductive_ind) = 0;
 ups_foreign : ind.(inductive_mind) <> owner;
 ups_parameters : ups_container.(ind_npars) = context_assumptions ups_container.(ind_params);
 ups_recorded : uniform = 1;
 ups_prefix : uniform <= ups_container.(ind_npars);
 ups_arity : ind_realargs ups_body = 1;
 ups_independent : forall actual, nested_indices_nonrecursive owner u ups_container.(ind_params)
   (firstn ups_container.(ind_npars) [actual]) ups_body;
 ups_abstracted : inductive -> term;
 ups_abstraction : forall marker, abstracts Σ ind marker ups_container ups_body ups_constructor uniform (ups_abstracted marker);
 ups_instance : forall marker actual,
   nested_generic_constructor_instance u uniform [actual] ups_container ups_body (ups_abstracted marker) =
   tProd ups_name ups_sort ups_result_sort actual (tInd marker u [])
}.
Definition parameter_view_marker heads actual := specialization_marker Σ.1 owner heads [actual] [].
Definition unary_parameter_open ind u uniform (source : unary_parameter_source ind u uniform) heads actual field :=
 nef_open ind u [actual] (parameter_view_marker heads actual)
   [nec_field (ups_name _ _ _ source) (ups_sort _ _ _ source) (ups_result_sort _ _ _ source) field (nec_result [])].
Lemma unary_parameter_open_checked ind u uniform (source : unary_parameter_source ind u uniform) heads Γ actual field :
 no_block_occ owner Γ (tInd ind u [actual]) ->
 generic_field_expansion_using abstracts Σ owner md ((parameter_view_marker heads actual,u)::heads) Γ actual field ->
 generic_field_expansion_using abstracts Σ owner md heads Γ (tInd ind u [actual])
   (unary_parameter_open ind u uniform source heads actual field).
Proof.
 intros free child. pose proof (specialization_marker_correct Σ.1 owner heads [actual] []) as fresh.
 unfold unary_parameter_open, parameter_view_marker in *.
 eapply gfe_open with (container := ups_container _ _ _ source) (body := ups_body _ _ _ source) (nrec := uniform).
 - exact (ups_declared _ _ _ source).
 - exact (ups_single _ _ _ source).
 - apply (ups_independent _ _ _ source).
 - exact (ups_index _ _ _ source).
 - exact (ups_foreign _ _ _ source).
 - exact (ups_parameters _ _ _ source).
 - exact (ups_prefix _ _ _ source).
 - symmetry. exact (ups_arity _ _ _ source).
 - rw (ups_recorded _ _ _ source). constructor.
 - exact (proj1 (andb_prop _ _ free)).
 - exact (smf_lookup _ _ _ _ _ _ fresh).
 - exact (smf_owner _ _ _ _ _ _ fresh).
 - exact (smf_heads _ _ _ _ _ _ fresh).
 - exact (smf_arguments _ _ _ _ _ _ fresh).
 - rw (ups_constructors _ _ _ source). constructor; [|constructor].
   exists (ups_abstracted _ _ _ source (specialization_marker Σ.1 owner heads [actual] [])). split; [apply (ups_abstraction _ _ _ source)|].
   rw (ups_instance _ _ _ source). apply gce_field; [exact child|apply gce_result; constructor].
 - exact (smf_index _ _ _ _ _ _ fresh).
Defined.

Context (catalog : forall ind u uniform, option (unary_parameter_source ind u uniform)).
Fixpoint open_parameter_view heads v : nested_expanded_field :=
 match v with
 | npv_nested ind u uniform [actual] [] =>
   match catalog ind u uniform with
   | Some source => unary_parameter_open ind u uniform source heads (parameter_view_term actual)
       (open_parameter_view ((parameter_view_marker heads (parameter_view_term actual),u)::heads) actual)
   | None => refine_active_closed heads (parameter_view_term v)
   end
 | npv_product na sA sB A B => if active_absent heads A then
     nef_product na sA sB A (open_parameter_view heads B) else nef_closed (parameter_view_term v)
 | _ => refine_active_closed heads (parameter_view_term v)
 end.
Lemma open_parameter_view_checked v : forall heads Γ,
 no_block_occ owner Γ (parameter_view_term v) ->
 generic_field_expansion_using abstracts Σ owner md heads Γ (parameter_view_term v) (open_parameter_view heads v).
Proof.
 revert v. fix IH 1. intros v heads Γ free. destruct v; cbn [open_parameter_view];
 try (apply refine_active_closed_checked; exact free).
 - destruct actuals as [|actual [|another actuals]]; try (apply refine_active_closed_checked; exact free).
   destruct residual; try (apply refine_active_closed_checked; exact free).
   destruct (catalog ind u uniform); [|apply refine_active_closed_checked; exact free].
   apply unary_parameter_open_checked; [exact free|]. apply IH.
   unfold no_block_occ in *. cbn in free.
   move/andP: free=> [/andP [scope _] /andP [_ /andP [absent _]]].
   now apply/andP.
 - destruct (active_absent heads A); [|apply gfe_closed; exact free].
   unfold no_block_occ in free. cbn in free.
   move/andP: free=> [/andP [domain_scope body_scope] /andP [domain_free body_free]].
   apply gfe_product.
   + unfold no_block_occ. now apply/andP.
   + apply IH. unfold no_block_occ. cbn. now apply/andP.
Defined.
Definition parameter_view_reopening (recorded : inductive -> option nat) : generic_reopening abstracts Σ owner md.
Proof.
 refine {| reopening_view := fun heads t => open_parameter_view heads (parameter_view_parse recorded t) |}.
 intros heads Γ t free.
 pose proof (open_parameter_view_checked (parameter_view_parse recorded t) heads Γ) as checked.
 rw parameter_view_parse_term in checked. now apply checked.
Defined.
End Opening.
