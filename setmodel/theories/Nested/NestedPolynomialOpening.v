(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.Nested.NestedParameterViews MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.
Require MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedGenericPositivity.
Require MetaRocq.SetModel.Nested.NestedGenericExpansion Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

(* ---- run 212: merged from NestedParameterViewOpening.v ---- *)
Module NestedParameterViewOpening.
(** Source-certified unary wrappers provide a first executable consumer of
    structured parameter views. Unlike repeated raw-term passes, opening
    recurses on the retained actual view. Termination is structural and needs
    neither a caller-supplied pass count nor disabled guard checking.
    Arbitrary recursive container schemas are not covered by this interface. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedParameterViews MetaRocq.SetModel.Nested.NestedGenericActiveRefinement MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion.
Import MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.NestedRepeatedSpecialization MetaRocq.SetModel.Nested.NestedPositivityExpansion.NestedFreshMarkers.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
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
End NestedParameterViewOpening.

(* ---- run 212: host file NestedPolynomialOpening.v ---- *)
(** Direct recursive occurrences become active references to the specialized
    family, as in the artifact's [arg_is_ind] case. Parameter occurrences retain
    their actual views and can open further containers. This interface covers
    single-parameter, unindexed polynomial sources, not arbitrary nested source
    constructors or the paper's general capture/independence conditions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICClosed
 PCUICInduction PCUICAstUtils.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedParameterViews NestedGenericActiveRefinement
 NestedExpansionNumbering NestedPositivityExpansion NestedGenericPositivity NestedGenericExpansion.
Import NestedPolynomialOpening.NestedParameterViewOpening MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.NestedRepeatedSpecialization MetaRocq.SetModel.Nested.NestedPositivityExpansion.NestedFreshMarkers.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Record polynomial_field := {
 pf_parameter : bool;
 pf_name : aname;
 pf_sort : sort;
 pf_result_sort : sort
}.
Definition polynomial_field_term field marker u actual depth :=
 if field.(pf_parameter) then lift0 depth actual else tInd marker u [].
Fixpoint polynomial_constructor_term fields marker u actual depth :=
 match fields with
 | [] => tInd marker u []
 | field::rest => tProd field.(pf_name) field.(pf_sort) field.(pf_result_sort)
     (polynomial_field_term field marker u actual depth)
     (polynomial_constructor_term rest marker u actual (S depth))
 end.
Fixpoint polynomial_constructor_expand fields marker u (parameter : nat -> nested_expanded_field) depth :=
 match fields with
 | [] => nec_result []
 | field::rest => nec_field field.(pf_name) field.(pf_sort) field.(pf_result_sort)
     (if field.(pf_parameter) then parameter depth else nef_active marker u [])
     (polynomial_constructor_expand rest marker u parameter (S depth))
 end.
Fixpoint polynomial_parameter_count fields : nat :=
 match fields with [] => 0 | field::rest =>
 if field.(pf_parameter) then S (polynomial_parameter_count rest) else polynomial_parameter_count rest end.
Definition polynomial_total_parameters templates := fold_right
 (fun fields count => (polynomial_parameter_count fields + count)%nat) 0 templates.
Lemma polynomial_constructor_copies fields marker u parameter copies :
 (forall depth, nested_field_copy_count (parameter depth) = copies) -> forall depth,
 nested_constructor_copy_count (polynomial_constructor_expand fields marker u parameter depth) =
 (polynomial_parameter_count fields * copies)%nat.
Proof.
 intros count. induction fields as [|field rest IH]; intro depth; cbn; [reflexivity|].
 rw IH. destruct field.(pf_parameter); cbn; [rw count|]; lia.
Qed.
Lemma polynomial_forest_copies templates marker u parameter copies :
 (forall depth, nested_field_copy_count (parameter depth) = copies) ->
 fold_right (fun c n => (nested_constructor_copy_count c + n)%nat) 0
   (map (fun fields => polynomial_constructor_expand fields marker u parameter 0) templates) =
 (polynomial_total_parameters templates * copies)%nat.
Proof.
 intro count. induction templates as [|fields rest IH]; cbn; [reflexivity|].
 rw (polynomial_constructor_copies _ _ _ _ _ count) IH.
 unfold polynomial_total_parameters in *. cbn. nia.
Qed.
Lemma polynomial_absent_lift owner n k t : no_ind_occ owner t -> no_ind_occ owner (lift n k t).
Proof.
 induction t using term_forall_list_ind in k |- *; cbn; intros h; rtoProp;
 unfold test_def in *; rw ?forallb_map; try now (repeat split; eauto).
 all: try (destruct (Nat.leb k n); reflexivity).
 all: solve [repeat split; eauto; solve_all].
Qed.
Lemma polynomial_free_lift owner Γ Δ depth actual : #|Δ| = (depth + #|Γ|)%nat ->
 no_block_occ owner Γ actual -> no_block_occ owner Δ (lift0 depth actual).
Proof.
 intros size. unfold no_block_occ. move/andP=> [scope absent]. apply/andP; split.
 - rw size Nat.add_comm. now apply closedn_lift.
 - now apply polynomial_absent_lift.
Qed.
Section Opening.
Context {cf : checker_flags} {gc : GuardChecker}
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Lemma polynomial_constructor_checked fields heads (Γ : context) marker u actual parameter :
 In (marker,u) heads ->
 (forall depth Δ, #|Δ| = (depth + #|Γ|)%nat ->
   generic_field_expansion_using abstracts Σ owner md heads Δ (lift0 depth actual) (parameter depth)) ->
 forall depth Δ, #|Δ| = (depth + #|Γ|)%nat ->
 generic_container_expansion_using abstracts Σ owner md heads Δ marker u
   (polynomial_constructor_term fields marker u actual depth)
   (polynomial_constructor_expand fields marker u parameter depth).
Proof.
 intros member parameters. induction fields as [|field rest IH]; intros depth Δ size; cbn.
 - apply gce_result. constructor.
 - apply gce_field.
   + unfold polynomial_field_term. destruct field.(pf_parameter).
     * now apply parameters.
     * apply gfe_active; [exact member|constructor].
   + apply IH. cbn. lia.
Defined.
Record polynomial_parameter_source (ind : inductive) (u : Instance.t) (uniform : nat) := {
 pps_container : mutual_inductive_body;
 pps_body : one_inductive_body;
 pps_templates : list (list polynomial_field);
 pps_declared : declared_inductive Σ ind pps_container pps_body;
 pps_single : pps_container.(ind_bodies) = [pps_body];
 pps_index : ind.(inductive_ind) = 0;
 pps_foreign : ind.(inductive_mind) <> owner;
 pps_parameters : pps_container.(ind_npars) = context_assumptions pps_container.(ind_params);
 pps_recorded : uniform = 1;
 pps_prefix : uniform <= pps_container.(ind_npars);
 pps_arity : ind_realargs pps_body = 1;
 pps_independent : forall actual, nested_indices_nonrecursive owner u pps_container.(ind_params)
   (firstn pps_container.(ind_npars) [actual]) pps_body;
 pps_sources : All2 (fun cd fields => forall marker actual, ∑ abstracted,
   abstracts Σ ind marker pps_container pps_body cd uniform abstracted *
   (nested_generic_constructor_instance u uniform [actual] pps_container pps_body abstracted =
     polynomial_constructor_term fields marker u actual 0)) pps_body.(ind_ctors) pps_templates
}.
(** The earlier wrapper interface is a one-constructor polynomial source. *)
Definition polynomial_of_unary ind u uniform
 (source : unary_parameter_source abstracts Σ owner ind u uniform) : polynomial_parameter_source ind u uniform.
Proof.
 refine {| pps_container := ups_container _ _ _ _ _ _ source;
   pps_body := ups_body _ _ _ _ _ _ source;
   pps_templates := [[{|pf_parameter := true; pf_name := ups_name _ _ _ _ _ _ source;
     pf_sort := ups_sort _ _ _ _ _ _ source; pf_result_sort := ups_result_sort _ _ _ _ _ _ source|}]];
   pps_declared := ups_declared _ _ _ _ _ _ source;
   pps_single := ups_single _ _ _ _ _ _ source;
   pps_index := ups_index _ _ _ _ _ _ source;
   pps_foreign := ups_foreign _ _ _ _ _ _ source;
   pps_parameters := ups_parameters _ _ _ _ _ _ source;
   pps_recorded := ups_recorded _ _ _ _ _ _ source;
   pps_prefix := ups_prefix _ _ _ _ _ _ source;
   pps_arity := ups_arity _ _ _ _ _ _ source;
   pps_independent := ups_independent _ _ _ _ _ _ source |}.
 rw (ups_constructors _ _ _ _ _ _ source). constructor; [|constructor].
 intros marker actual. exists (ups_abstracted _ _ _ _ _ _ source marker).
 split; [apply (ups_abstraction _ _ _ _ _ _ source)|].
 change (nested_generic_constructor_instance u uniform [actual]
   (ups_container _ _ _ _ _ _ source) (ups_body _ _ _ _ _ _ source)
   (ups_abstracted _ _ _ _ _ _ source marker) =
   tProd (ups_name _ _ _ _ _ _ source) (ups_sort _ _ _ _ _ _ source)
     (ups_result_sort _ _ _ _ _ _ source) (lift0 0 actual) (tInd marker u [])).
 rw lift0_id.
 apply (ups_instance _ _ _ _ _ _ source).
Defined.
Definition polynomial_marker heads actual := specialization_marker Σ.1 owner heads [actual] [].
Definition polynomial_open ind u uniform (source : polynomial_parameter_source ind u uniform) heads actual parameter :=
 let marker := polynomial_marker heads actual in
 nef_open ind u [actual] marker
   (map (fun fields => polynomial_constructor_expand fields marker u parameter 0) (pps_templates _ _ _ source)).
Lemma polynomial_open_checked ind u uniform (source : polynomial_parameter_source ind u uniform) heads Γ actual parameter :
 no_block_occ owner Γ (tInd ind u [actual]) ->
 (forall depth Δ, #|Δ| = (depth + #|Γ|)%nat ->
   generic_field_expansion_using abstracts Σ owner md ((polynomial_marker heads actual,u)::heads) Δ
     (lift0 depth actual) (parameter depth)) ->
 generic_field_expansion_using abstracts Σ owner md heads Γ (tInd ind u [actual])
   (polynomial_open ind u uniform source heads actual parameter).
Proof.
 intros free parameters. pose proof (specialization_marker_correct Σ.1 owner heads [actual] []) as fresh.
 unfold polynomial_open, polynomial_marker in *.
 eapply gfe_open with (container := pps_container _ _ _ source) (body := pps_body _ _ _ source) (nrec := uniform).
 - exact (pps_declared _ _ _ source).
 - exact (pps_single _ _ _ source).
 - apply (pps_independent _ _ _ source).
 - exact (pps_index _ _ _ source).
 - exact (pps_foreign _ _ _ source).
 - exact (pps_parameters _ _ _ source).
 - exact (pps_prefix _ _ _ source).
 - symmetry. exact (pps_arity _ _ _ source).
 - rw (pps_recorded _ _ _ source). constructor.
 - exact (proj1 (andb_prop _ _ free)).
 - exact (smf_lookup _ _ _ _ _ _ fresh).
 - exact (smf_owner _ _ _ _ _ _ fresh).
 - exact (smf_heads _ _ _ _ _ _ fresh).
 - exact (smf_arguments _ _ _ _ _ _ fresh).
 - pose proof (pps_sources _ _ _ source) as sources.
   induction sources as [|cd fields cds templates first rest IH]; cbn; constructor; [|exact IH].
   destruct (first (specialization_marker Σ.1 owner heads [actual] []) actual) as [abstracted [abstraction instance]].
   exists abstracted. split; [exact abstraction|]. rw instance.
   apply polynomial_constructor_checked with (Γ := Γ); [now left|exact parameters|reflexivity].
 - exact (smf_index _ _ _ _ _ _ fresh).
Defined.
Context (catalog : forall ind u uniform, option (polynomial_parameter_source ind u uniform)).
Fixpoint open_polynomial_view heads shift v : nested_expanded_field :=
 match v with
 | npv_nested ind u uniform [actual] [] =>
   match catalog ind u uniform with
   | Some source =>
     let term := lift0 shift (parameter_view_term actual) in
     polynomial_open ind u uniform source heads term
       (fun depth => open_polynomial_view ((polynomial_marker heads term,u)::heads) (depth+shift)%nat actual)
   | None => refine_active_closed heads (lift0 shift (parameter_view_term v))
   end
 | _ => refine_active_closed heads (lift0 shift (parameter_view_term v))
 end.
(** Exact finite allocation bound. A self field contributes no copies;
    repeated parameter fields may duplicate the actual's finite expansion. *)
Fixpoint polynomial_view_copies v : nat :=
 match v with
 | npv_nested ind u uniform [actual] [] =>
   match catalog ind u uniform with
   | Some source => S (polynomial_total_parameters (pps_templates _ _ _ source) * polynomial_view_copies actual)%nat
   | None => 0
   end
 | _ => 0
 end.
Lemma open_polynomial_view_copies v : forall heads shift,
 nested_field_copy_count (open_polynomial_view heads shift v) = polynomial_view_copies v.
Proof.
 revert v. fix IH 1. intros v heads shift. destruct v; cbn [open_polynomial_view polynomial_view_copies];
 try apply refine_active_closed_copy_count.
 destruct actuals as [|actual [|another actuals]]; try apply refine_active_closed_copy_count.
 destruct residual; try apply refine_active_closed_copy_count.
 destruct (catalog ind u uniform); [|apply refine_active_closed_copy_count].
 cbn [polynomial_open nested_field_copy_count]. f_equal.
 apply polynomial_forest_copies. intro depth. apply IH.
Qed.
Lemma open_polynomial_view_checked v : forall heads Γ shift,
 no_block_occ owner Γ (lift0 shift (parameter_view_term v)) ->
 generic_field_expansion_using abstracts Σ owner md heads Γ (lift0 shift (parameter_view_term v))
   (open_polynomial_view heads shift v).
Proof.
 revert v. fix IH 1. intros v heads Γ shift free. destruct v; cbn [open_polynomial_view];
 try (apply refine_active_closed_checked; exact free).
 destruct actuals as [|actual [|another actuals]]; try (apply refine_active_closed_checked; exact free).
 destruct residual; try (apply refine_active_closed_checked; exact free).
 destruct (catalog ind u uniform); [|apply refine_active_closed_checked; exact free].
 apply polynomial_open_checked; [exact free|]. intros depth Δ size.
 assert (actual_free : no_block_occ owner Γ (lift0 shift (parameter_view_term actual))).
 { unfold no_block_occ in *. cbn in free.
   move/andP: free=> [/andP [scope _] /andP [_ /andP [absent _]]]. now apply/andP. }
 pose proof (polynomial_free_lift owner Γ Δ depth _ size actual_free) as shifted.
 assert (compose : lift0 depth (lift0 shift (parameter_view_term actual)) = lift0 (depth+shift) (parameter_view_term actual)).
 { apply simpl_lift; lia. }
 rw compose in shifted. rw compose.
 apply IH. exact shifted.
Defined.
Definition polynomial_view_reopening (recorded : inductive -> option nat) : generic_reopening abstracts Σ owner md.
Proof.
 refine {| reopening_view := fun heads t => open_polynomial_view heads 0 (parameter_view_parse recorded t) |}.
 intros heads Γ t free.
 pose proof (open_polynomial_view_checked (parameter_view_parse recorded t) heads Γ 0) as checked.
 rw parameter_view_parse_term lift0_id in checked. now apply checked.
Defined.
End Opening.
