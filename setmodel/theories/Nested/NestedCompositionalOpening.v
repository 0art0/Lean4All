(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedGenericPositivity.
Require MetaRocq.SetModel.Nested.NestedParameterViews MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
(** Specialization operators close over previously certified containers.
    Source recipes preserve nested applications, as in the PLDI artifact's
    [arg_is_nested] case. Self references stay active; parameter substitutions
    are continuations that retain lexical heads and binder depth. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPolynomialOpening NestedParameterViews
 NestedGenericExpansion NestedGenericPositivity NestedGenericActiveRefinement
 NestedPositivityExpansion.
Import MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.NestedRepeatedSpecialization MetaRocq.SetModel.Nested.NestedPositivityExpansion.NestedFreshMarkers.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Inductive nested_source_recipe :=
 | nsr_parameter
 | nsr_self
 | nsr_apply (ind : inductive) (u : Instance.t) (uniform : nat) (actual : nested_source_recipe).
Fixpoint source_recipe_term recipe marker u actual depth :=
 match recipe with
 | nsr_parameter => lift0 depth actual
 | nsr_self => tInd marker u []
 | nsr_apply ind ui _ child => tInd ind ui [source_recipe_term child marker u actual depth]
 end.
Fixpoint source_recipe_foreign owner recipe : bool :=
 match recipe with
 | nsr_parameter | nsr_self => true
 | nsr_apply ind _ _ child => negb (owner == ind.(inductive_mind)) && source_recipe_foreign owner child
 end.
Lemma source_recipe_lift recipe marker u actual depth extra :
 lift0 extra (source_recipe_term recipe marker u actual depth) =
 source_recipe_term recipe marker u actual (extra+depth)%nat.
Proof. induction recipe; cbn; [apply simpl_lift; lia|reflexivity|now rw IHrecipe]. Qed.
Lemma source_recipe_free recipe owner marker u actual Γ Δ depth :
 marker.(inductive_mind) <> owner -> source_recipe_foreign owner recipe ->
 #|Δ| = (depth + #|Γ|)%nat -> no_block_occ owner Γ actual ->
 no_block_occ owner Δ (source_recipe_term recipe marker u actual depth).
Proof.
 intros foreign valid size free. induction recipe; cbn in valid |- *.
 - now apply (polynomial_free_lift owner Γ Δ depth).
 - unfold no_block_occ. cbn. rw andb_true_r. destruct (eqb_spec owner (inductive_mind marker)); [congruence|reflexivity].
 - move/andP: valid=> [name child]. specialize (IHrecipe child).
   unfold no_block_occ in *. cbn. move/andP: IHrecipe=> [scope absent].
   now rw scope absent name.
Qed.
Record nested_source_field := {
 nsf_name : aname; nsf_sort : sort; nsf_result_sort : sort; nsf_recipe : nested_source_recipe
}.
Fixpoint source_constructor_term fields marker u actual depth :=
 match fields with
 | [] => tInd marker u []
 | field::rest => tProd field.(nsf_name) field.(nsf_sort) field.(nsf_result_sort)
   (source_recipe_term field.(nsf_recipe) marker u actual depth)
   (source_constructor_term rest marker u actual (S depth))
 end.
Definition source_constructor_foreign owner fields := forallb (fun field => source_recipe_foreign owner field.(nsf_recipe)) fields.
Section Opening.
Context {cf : checker_flags} {gc : GuardChecker}
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Record certified_container_operator (ind : inductive) (u : Instance.t) (uniform : nat) := {
 cco_foreign : ind.(inductive_mind) <> owner;
 cco_recorded : uniform = 1;
 cco_run : list nesting_head -> term -> (list nesting_head -> nat -> nested_expanded_field) -> nested_expanded_field;
 cco_checked : forall heads Γ actual parameter,
   no_block_occ owner Γ (tInd ind u [actual]) ->
   (forall more depth Δ, incl heads more -> #|Δ| = (depth + #|Γ|)%nat ->
     generic_field_expansion_using abstracts Σ owner md more Δ (lift0 depth actual) (parameter more depth)) ->
   generic_field_expansion_using abstracts Σ owner md heads Γ (tInd ind u [actual]) (cco_run heads actual parameter)
}.
Definition polynomial_operator ind u uniform (source : polynomial_parameter_source abstracts Σ owner ind u uniform) :
 certified_container_operator ind u uniform.
Proof.
 refine {| cco_foreign := pps_foreign _ _ _ _ _ _ source;
   cco_recorded := pps_recorded _ _ _ _ _ _ source;
   cco_run := fun heads actual parameter => polynomial_open _ Σ owner ind u uniform source heads actual
     (fun depth => parameter ((polynomial_marker Σ owner heads actual,u)::heads) depth) |}.
 intros heads Γ actual parameter free parameters. apply polynomial_open_checked; [exact free|].
 intros depth Δ size. apply parameters; [intros x member; now right|exact size].
Defined.
(** Exposure is the existing syntactic diagnostic; it is not a typing,
    capture-admissibility, or semantic covariance certificate. *)
Definition container_operator_exposes ind u uniform (op : certified_container_operator ind u uniform) :=
 forall heads actual parameter,
 (forall more depth, incl heads more -> nested_active_field_exposed more (parameter more depth)) ->
 nested_active_field_exposed heads (cco_run _ _ _ op heads actual parameter).
Lemma polynomial_template_exposed fields heads marker u parameter :
 (forall depth, nested_active_field_exposed heads (parameter depth)) -> forall depth,
 nested_active_constructor_exposed heads (polynomial_constructor_expand fields marker u parameter depth).
Proof.
 intro parameters. induction fields as [|field rest IH]; intro depth; cbn; [reflexivity|].
 rw IH andb_true_r. destruct field.(pf_parameter); [apply parameters|reflexivity].
Qed.
Lemma polynomial_operator_exposes ind u uniform source :
 container_operator_exposes ind u uniform (polynomial_operator ind u uniform source).
Proof.
 intros heads actual parameter parameters.
 change (forallb (nested_active_constructor_exposed ((polynomial_marker Σ owner heads actual,u)::heads))
   (map (fun fields => polynomial_constructor_expand fields (polynomial_marker Σ owner heads actual) u
     (fun depth => parameter ((polynomial_marker Σ owner heads actual,u)::heads) depth) 0)
     (pps_templates _ _ _ _ _ _ source))).
 rw forallb_map. apply forallb_forall. intros fields member.
 apply polynomial_template_exposed. intro depth. apply parameters. intros x present. now right.
Qed.
Context (earlier : forall ind u uniform, option (certified_container_operator ind u uniform)).
Fixpoint compile_source_recipe recipe heads marker u actual parameter depth :=
 match recipe with
 | nsr_parameter => parameter heads depth
 | nsr_self => nef_active marker u []
 | nsr_apply ind ui uniform child =>
   match earlier ind ui uniform with
   | Some op => cco_run _ _ _ op heads (source_recipe_term child marker u actual depth)
       (fun more extra => compile_source_recipe child more marker u actual parameter (extra+depth)%nat)
   | None => nef_closed (source_recipe_term recipe marker u actual depth)
   end
 end.
Lemma compile_source_recipe_checked recipe base Γ marker u actual parameter :
 In (marker,u) base -> marker.(inductive_mind) <> owner ->
 source_recipe_foreign owner recipe -> no_block_occ owner Γ actual ->
 (forall heads depth Δ, incl base heads -> #|Δ| = (depth + #|Γ|)%nat ->
   generic_field_expansion_using abstracts Σ owner md heads Δ (lift0 depth actual) (parameter heads depth)) ->
 forall heads depth Δ, incl base heads -> #|Δ| = (depth + #|Γ|)%nat ->
 generic_field_expansion_using abstracts Σ owner md heads Δ
   (source_recipe_term recipe marker u actual depth)
   (compile_source_recipe recipe heads marker u actual parameter depth).
Proof.
 intros member foreign valid free parameters. induction recipe as [| |ind ui uniform child IH];
 intros heads depth Δ inclusion size; cbn.
 - now apply parameters.
 - apply gfe_active; [now apply inclusion|constructor].
 - assert (whole : no_block_occ owner Δ (tInd ind ui [source_recipe_term child marker u actual depth])).
   { apply (source_recipe_free (nsr_apply ind ui uniform child) owner marker u actual Γ Δ depth); assumption. }
   move/andP: valid=> [name child_valid]. destruct (earlier ind ui uniform) as [op|].
   + apply (cco_checked _ _ _ op); [exact whole|]. intros more extra Ξ extends length.
     rw source_recipe_lift. apply IH; [exact child_valid| |lia].
     intros x present. apply extends. now apply inclusion.
   + now apply gfe_closed.
Defined.
Fixpoint compile_source_constructor fields heads marker u actual parameter depth :=
 match fields with
 | [] => nec_result []
 | field::rest => nec_field field.(nsf_name) field.(nsf_sort) field.(nsf_result_sort)
   (compile_source_recipe field.(nsf_recipe) heads marker u actual parameter depth)
   (compile_source_constructor rest heads marker u actual parameter (S depth))
 end.
Lemma compile_source_constructor_checked fields heads Γ marker u actual parameter :
 In (marker,u) heads -> marker.(inductive_mind) <> owner ->
 source_constructor_foreign owner fields -> no_block_occ owner Γ actual ->
 (forall more depth Δ, incl heads more -> #|Δ| = (depth + #|Γ|)%nat ->
   generic_field_expansion_using abstracts Σ owner md more Δ (lift0 depth actual) (parameter more depth)) ->
 forall depth Δ, #|Δ| = (depth + #|Γ|)%nat ->
 generic_container_expansion_using abstracts Σ owner md heads Δ marker u
   (source_constructor_term fields marker u actual depth)
   (compile_source_constructor fields heads marker u actual parameter depth).
Proof.
 intros member foreign valid free parameters. induction fields as [|field rest IH]; intros depth Δ size; cbn.
 - apply gce_result. constructor.
 - move/andP: valid=> [field_valid rest_valid]. apply gce_field.
   + apply (compile_source_recipe_checked _ heads Γ); try assumption. intros x present. exact present.
   + apply IH; [exact rest_valid|cbn; lia].
Defined.
Fixpoint source_recipe_registered recipe : bool :=
 match recipe with
 | nsr_parameter | nsr_self => true
 | nsr_apply ind u uniform child => isSome (earlier ind u uniform) && source_recipe_registered child
 end.
Definition source_constructor_registered fields := forallb (fun field => source_recipe_registered field.(nsf_recipe)) fields.
Lemma compile_source_recipe_exposed
 (complete : forall ind u uniform op, earlier ind u uniform = Some op -> container_operator_exposes ind u uniform op)
 recipe base marker u actual parameter :
 source_recipe_registered recipe ->
 (forall heads depth, incl base heads -> nested_active_field_exposed heads (parameter heads depth)) ->
 forall heads depth, incl base heads ->
 nested_active_field_exposed heads (compile_source_recipe recipe heads marker u actual parameter depth).
Proof.
 intros registered parameters. induction recipe as [| |ind ui uniform child IH]; intros heads depth extends; cbn.
 - now apply parameters.
 - reflexivity.
 - cbn in registered. move/andP: registered=> [found child_registered].
   destruct (earlier ind ui uniform) as [op|] eqn:lookup; [|discriminate].
   apply (complete _ _ _ _ lookup). intros more extra growth.
   apply IH; [exact child_registered|]. intros x present. apply growth. now apply extends.
Qed.
Lemma compile_source_constructor_exposed
 (complete : forall ind u uniform op, earlier ind u uniform = Some op -> container_operator_exposes ind u uniform op)
 fields heads marker u actual parameter :
 source_constructor_registered fields ->
 (forall more depth, incl heads more -> nested_active_field_exposed more (parameter more depth)) ->
 forall depth, nested_active_constructor_exposed heads (compile_source_constructor fields heads marker u actual parameter depth).
Proof.
 intros registered parameters. induction fields as [|field rest IH]; intro depth; cbn; [reflexivity|].
 move/andP: registered=> [first rest_registered].
 rw (IH rest_registered) andb_true_r.
 apply (compile_source_recipe_exposed complete _ heads); [exact first|exact parameters|intros x present; exact present].
Qed.
Record compositional_parameter_source (ind : inductive) (u : Instance.t) (uniform : nat) := {
 cps_container : mutual_inductive_body;
 cps_body : one_inductive_body;
 cps_templates : list (list nested_source_field);
 cps_declared : declared_inductive Σ ind cps_container cps_body;
 cps_single : cps_container.(ind_bodies) = [cps_body];
 cps_index : ind.(inductive_ind) = 0;
 cps_foreign : ind.(inductive_mind) <> owner;
 cps_parameters : cps_container.(ind_npars) = context_assumptions cps_container.(ind_params);
 cps_recorded : uniform = 1;
 cps_prefix : uniform <= cps_container.(ind_npars);
 cps_arity : ind_realargs cps_body = 1;
 cps_independent : forall actual, nested_indices_nonrecursive owner u cps_container.(ind_params)
   (firstn cps_container.(ind_npars) [actual]) cps_body;
 cps_sources : All2 (fun cd fields => is_true (source_constructor_foreign owner fields) *
   (forall marker actual, ∑ abstracted,
    abstracts Σ ind marker cps_container cps_body cd uniform abstracted *
    (nested_generic_constructor_instance u uniform [actual] cps_container cps_body abstracted =
      source_constructor_term fields marker u actual 0))) cps_body.(ind_ctors) cps_templates
}.
Definition compositional_operator ind u uniform (source : compositional_parameter_source ind u uniform) :
 certified_container_operator ind u uniform.
Proof.
 refine {| cco_foreign := cps_foreign _ _ _ source; cco_recorded := cps_recorded _ _ _ source;
   cco_run := fun heads actual parameter =>
     let marker := specialization_marker Σ.1 owner heads [actual] [] in
     nef_open ind u [actual] marker
       (map (fun fields => compile_source_constructor fields ((marker,u)::heads) marker u actual parameter 0)
         (cps_templates _ _ _ source)) |}.
 intros heads Γ actual parameter free parameters.
 pose proof (specialization_marker_correct Σ.1 owner heads [actual] []) as fresh.
 assert (actual_free : no_block_occ owner Γ actual).
 { unfold no_block_occ in *. cbn in free.
   move/andP: free=> [/andP [scope _] /andP [_ /andP [absent _]]]. now apply/andP. }
 eapply gfe_open with (container := cps_container _ _ _ source) (body := cps_body _ _ _ source) (nrec := uniform).
 - exact (cps_declared _ _ _ source).
 - exact (cps_single _ _ _ source).
 - apply (cps_independent _ _ _ source).
 - exact (cps_index _ _ _ source).
 - exact (cps_foreign _ _ _ source).
 - exact (cps_parameters _ _ _ source).
 - exact (cps_prefix _ _ _ source).
 - symmetry. exact (cps_arity _ _ _ source).
 - rw (cps_recorded _ _ _ source). constructor.
 - exact (proj1 (andb_prop _ _ free)).
 - exact (smf_lookup _ _ _ _ _ _ fresh).
 - exact (smf_owner _ _ _ _ _ _ fresh).
 - exact (smf_heads _ _ _ _ _ _ fresh).
 - exact (smf_arguments _ _ _ _ _ _ fresh).
 - pose proof (cps_sources _ _ _ source) as sources.
   induction sources as [|cd fields cds templates [valid first] rest IH]; cbn; constructor; [|exact IH].
   destruct (first (specialization_marker Σ.1 owner heads [actual] []) actual) as [abstracted [abstraction instance]].
   exists abstracted. split; [exact abstraction|]. rw instance.
   apply compile_source_constructor_checked with (Γ := Γ).
   + now left.
   + exact (smf_owner _ _ _ _ _ _ fresh).
   + exact valid.
   + exact actual_free.
   + intros more depth Δ extends size. apply parameters; [|exact size].
     intros x member. apply extends. now right.
   + reflexivity.
 - exact (smf_index _ _ _ _ _ _ fresh).
Defined.

Lemma compositional_operator_exposes
 (complete : forall ind u uniform op, earlier ind u uniform = Some op -> container_operator_exposes ind u uniform op)
 ind u uniform source :
 forallb source_constructor_registered (cps_templates ind u uniform source) ->
 container_operator_exposes ind u uniform (compositional_operator ind u uniform source).
Proof.
 intros registered heads actual parameter parameters.
 change (forallb (nested_active_constructor_exposed ((specialization_marker Σ.1 owner heads [actual] [],u)::heads))
   (map (fun fields => compile_source_constructor fields
     ((specialization_marker Σ.1 owner heads [actual] [],u)::heads)
     (specialization_marker Σ.1 owner heads [actual] []) u actual parameter 0) (cps_templates ind u uniform source))).
 rw forallb_map. apply forallb_forall.
 intros fields member. apply (compile_source_constructor_exposed complete).
 - exact ((proj1 (forallb_forall _ _) registered) fields member).
 - intros more depth extends. apply parameters. intros x present. apply extends. now right.
Qed.

(** The final catalog can contain operators built in several earlier stages.
    Recursion here is only on the structured actual, never on a self call. *)
Fixpoint open_compositional_view heads shift v : nested_expanded_field :=
 match v with
 | npv_nested ind u uniform [actual] [] =>
   match earlier ind u uniform with
   | Some op => cco_run _ _ _ op heads (lift0 shift (parameter_view_term actual))
       (fun more depth => open_compositional_view more (depth+shift)%nat actual)
   | None => refine_active_closed heads (lift0 shift (parameter_view_term v))
   end
 | _ => refine_active_closed heads (lift0 shift (parameter_view_term v))
 end.
(** A sufficient structural fragment for complete exposure: registered
    unary nested views ending at a listed active head. This is a theorem-side
    condition, not a change to the production positivity checker. *)
Fixpoint registered_active_view base v : bool :=
 match v with
 | npv_head ind u [] => active_headb base ind u
 | npv_nested ind u uniform [actual] [] => isSome (earlier ind u uniform) && registered_active_view base actual
 | _ => false
 end.
Lemma open_compositional_view_exposed
 (complete : forall ind u uniform op, earlier ind u uniform = Some op -> container_operator_exposes ind u uniform op)
 v base : registered_active_view base v -> forall heads shift, incl base heads ->
 nested_active_field_exposed heads (open_compositional_view heads shift v).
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
   destruct residual; try discriminate.
   move/andP: valid=> [found child].
   destruct (earlier ind u uniform) as [op|] eqn:lookup; [|discriminate].
   apply (complete _ _ _ _ lookup). intros more depth growth.
   apply IH; [exact child|]. intros x present. apply growth. now apply extends.
Qed.
Lemma open_compositional_view_checked v : forall heads Γ shift,
 no_block_occ owner Γ (lift0 shift (parameter_view_term v)) ->
 generic_field_expansion_using abstracts Σ owner md heads Γ (lift0 shift (parameter_view_term v))
   (open_compositional_view heads shift v).
Proof.
 revert v. fix IH 1. intros v heads Γ shift free. destruct v; cbn [open_compositional_view];
 try (apply refine_active_closed_checked; exact free).
 destruct actuals as [|actual [|another actuals]]; try (apply refine_active_closed_checked; exact free).
 destruct residual; try (apply refine_active_closed_checked; exact free).
 destruct (earlier ind u uniform) as [op|]; [|apply refine_active_closed_checked; exact free].
 apply (cco_checked _ _ _ op); [exact free|]. intros more depth Δ extends size.
 assert (actual_free : no_block_occ owner Γ (lift0 shift (parameter_view_term actual))).
 { unfold no_block_occ in *. cbn in free.
   move/andP: free=> [/andP [scope _] /andP [_ /andP [absent _]]]. now apply/andP. }
 pose proof (polynomial_free_lift owner Γ Δ depth _ size actual_free) as shifted.
 assert (compose : lift0 depth (lift0 shift (parameter_view_term actual)) = lift0 (depth+shift) (parameter_view_term actual)).
 { apply simpl_lift; lia. }
 rw compose in shifted. rw compose. apply IH. exact shifted.
Defined.
Definition compositional_view_reopening (recorded : inductive -> option nat) : generic_reopening abstracts Σ owner md.
Proof.
 refine {| reopening_view := fun heads t => open_compositional_view heads 0 (parameter_view_parse recorded t) |}.
 intros heads Γ t free.
 pose proof (open_compositional_view_checked (parameter_view_parse recorded t) heads Γ 0) as checked.
 rw parameter_view_parse_term lift0_id in checked. now apply checked.
Defined.
End Opening.

(* ---- run 212: merged from NestedCompositionalShape.v ---- *)
Module NestedCompositionalShape.
(** A structural output theorem for the automatic one-parameter catalog.
    Successful registered actuals produce nullary family fields throughout:
    no closed foreign application or hidden function domain remains. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedParameterViews MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.
Import MetaRocq.SetModel.Nested.NestedPositivityExpansion.NestedFreshMarkers.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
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
End NestedCompositionalShape.
