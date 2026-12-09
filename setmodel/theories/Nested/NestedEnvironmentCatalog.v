(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.Nested.NestedCompositionalOpening.
Require MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedParameterViews.
(** Build specialization operators in declaration order. Each operator closes
    over the catalog for the strictly earlier suffix. Direct self calls are
    recipes, not recursive catalog lookups. Unsupported declarations are absent
    from this partial catalog; this is not a production acceptance test. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedSourceExtraction NestedCompositionalOpening
 NestedGenericPositivity NestedGenericActiveRefinement NestedParameterViews.
Import MetaRocq.SetModel.Nested.NestedCompositionalOpening.NestedCompositionalShape MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.NestedRepeatedSpecialization.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition environment_source_check owner ind container body :=
 negb (ind.(inductive_mind) == owner) && (ind.(inductive_ind) == 0) &&
 (container.(ind_npars) == 1) &&
 (container.(ind_npars) == context_assumptions container.(ind_params)) &&
 (abstract_ind_instance container == []) &&
 (firstn 1 (to_extended_list (smash_context [] container.(ind_params))) == [tRel 0]) &&
 (ind_realargs body == 1) && (body.(ind_indices) == []).
Record environment_source_metadata owner ind container body : Prop := {
 esm_foreign : ind.(inductive_mind) <> owner;
 esm_index : ind.(inductive_ind) = 0;
 esm_count : container.(ind_npars) = 1;
 esm_parameters : container.(ind_npars) = context_assumptions container.(ind_params);
 esm_instance : abstract_ind_instance container = [];
 esm_formal : firstn 1 (to_extended_list (smash_context [] container.(ind_params))) = [tRel 0];
 esm_arity : ind_realargs body = 1;
 esm_indices : body.(ind_indices) = []
}.
Lemma environment_source_check_sound owner ind container body :
 environment_source_check owner ind container body -> environment_source_metadata owner ind container body.
Proof.
 unfold environment_source_check. move/andP=> [/andP [/andP [/andP [/andP [/andP [/andP
   [foreign index] count] parameters] instance] formal] arity] indices].
 constructor; try (apply eqb_eq; assumption).
 intro same. rw same eqb_refl in foreign. discriminate.
Qed.
Section Catalog.
Context {cf : checker_flags} {gc : GuardChecker}.
Context (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body)
 (recorded : inductive -> option nat).
Definition environment_source ind (u : Instance.t) uniform :
 option (compositional_parameter_source generic_reduction_abstraction Σ owner ind u uniform).
Proof.
 destruct u as [|level levels]; [|exact None].
 destruct (recorded ind == Some uniform) eqn:recorded_count; [|exact None].
 destruct (lookup_env Σ.1 ind.(inductive_mind)) as [decl|] eqn:lookup; [|exact None].
 destruct decl as [constant|container]; [exact None|].
 destruct container.(ind_bodies) as [|body [|other bodies]] eqn:single; [exact None| |exact None].
 destruct (environment_source_check owner ind container body) eqn:valid; [|exact None].
 pose proof (environment_source_check_sound _ _ _ _ valid) as meta.
 refine (read_compositional_source Σ recorded owner ind uniform container body _ single
   (esm_index _ _ _ _ meta) (esm_foreign _ _ _ _ meta) (esm_count _ _ _ _ meta)
   (esm_parameters _ _ _ _ meta) (esm_instance _ _ _ _ meta) (esm_formal _ _ _ _ meta)
   (esm_arity _ _ _ _ meta) _).
 - split.
   + now apply lookup_global_Some_if_In.
   + rw single (esm_index _ _ _ _ meta). reflexivity.
 - intro actual. unfold nested_indices_nonrecursive. rw (esm_indices _ _ _ _ meta). reflexivity.
Defined.
Lemma environment_source_recorded ind u uniform source :
 environment_source ind u uniform = Some source -> recorded ind = Some uniform.
Proof.
 unfold environment_source. destruct u; [|discriminate].
 destruct (recorded ind == Some uniform) eqn:valid; [|discriminate].
 intro found. now apply eqb_eq.
Qed.
Definition exposing_catalog := forall ind u uniform, option
 (∑ op : certified_container_operator generic_reduction_abstraction Σ owner md ind u uniform,
   container_operator_exposes generic_reduction_abstraction Σ owner md ind u uniform op /\
   container_operator_nullary generic_reduction_abstraction Σ owner md ind u uniform op).
Definition catalog_operators (entries : exposing_catalog) ind u uniform :=
 option_map (fun entry => entry.π1) (entries ind u uniform).
Lemma catalog_operators_expose entries ind u uniform op : catalog_operators entries ind u uniform = Some op ->
 container_operator_exposes generic_reduction_abstraction Σ owner md ind u uniform op.
Proof.
 unfold catalog_operators. destruct (entries ind u uniform) as [[candidate [exposes nullary]]|]; [|discriminate].
 intro found. inversion found; subst. exact exposes.
Qed.
Lemma catalog_operators_nullary entries ind u uniform op : catalog_operators entries ind u uniform = Some op ->
 container_operator_nullary generic_reduction_abstraction Σ owner md ind u uniform op.
Proof.
 unfold catalog_operators. destruct (entries ind u uniform) as [[candidate [exposes nullary]]|]; [|discriminate].
 intro found. inversion found; subst. exact nullary.
Qed.
Definition extend_environment_catalog (name : kername) (earlier : exposing_catalog) : exposing_catalog.
Proof.
 intros ind u uniform.
 destruct (ind.(inductive_mind) == name) eqn:same; [|exact (earlier ind u uniform)].
 destruct (environment_source ind u uniform) as [source|]; [|exact None].
 destruct (forallb (source_constructor_registered _ Σ owner md (catalog_operators earlier))
   (cps_templates _ _ _ _ _ _ source)) eqn:registered; [|exact None].
 refine (Some (@existT _ _
   (compositional_operator _ Σ owner md (catalog_operators earlier) ind u uniform source) _)).
 split.
 - apply compositional_operator_exposes; [exact (catalog_operators_expose earlier)|exact registered].
 - apply compositional_operator_nullary; [exact (catalog_operators_nullary earlier)|exact registered].
Defined.
Fixpoint build_environment_catalog (names : list kername) : exposing_catalog :=
 match names with
 | [] => fun _ _ _ => None
 | name::rest => extend_environment_catalog name (build_environment_catalog rest)
 end.
Lemma build_environment_catalog_member names ind u uniform entry :
 build_environment_catalog names ind u uniform = Some entry -> In ind.(inductive_mind) names.
Proof.
 induction names as [|name rest IH]; [discriminate|].
 cbn [build_environment_catalog]. unfold extend_environment_catalog.
 destruct (ind.(inductive_mind) == name) eqn:same.
 - intro found. left. symmetry. now apply eqb_eq.
 - intro found. right. now apply IH.
Qed.
Lemma catalog_operators_member names ind u uniform op :
 catalog_operators (build_environment_catalog names) ind u uniform = Some op ->
 In ind.(inductive_mind) names.
Proof.
 unfold catalog_operators. destruct (build_environment_catalog names ind u uniform) as [entry|] eqn:found;
 [|discriminate]. intro ok. now apply (build_environment_catalog_member names ind u uniform entry).
Qed.
Fixpoint source_recipe_dependencies recipe : list kername :=
 match recipe with
 | nsr_parameter | nsr_self => []
 | nsr_apply ind _ _ child => ind.(inductive_mind)::source_recipe_dependencies child
 end.
Lemma registered_recipe_dependencies names recipe :
 source_recipe_registered _ Σ owner md (catalog_operators (build_environment_catalog names)) recipe ->
 Forall (fun name => In name names) (source_recipe_dependencies recipe).
Proof.
 induction recipe; cbn.
 - intro valid. constructor.
 - intro valid. constructor.
 - move/andP=> [registered child]. constructor; [|now apply IHrecipe].
   destruct (catalog_operators (build_environment_catalog names) ind u uniform) as [op|] eqn:found;
   [|discriminate]. now apply (catalog_operators_member names ind u uniform op).
Qed.
Lemma registered_constructor_dependencies names fields :
 source_constructor_registered _ Σ owner md (catalog_operators (build_environment_catalog names)) fields ->
 Forall (fun field => Forall (fun name => In name names) (source_recipe_dependencies field.(nsf_recipe))) fields.
Proof.
 induction fields as [|field rest IH]; [intro valid; constructor|].
 move/andP=> [first tail]. constructor; [now apply registered_recipe_dependencies|now apply IH].
Qed.
Lemma build_environment_catalog_recorded names ind u uniform entry :
 build_environment_catalog names ind u uniform = Some entry -> recorded ind = Some uniform.
Proof.
 induction names as [|name rest IH]; [discriminate|].
 cbn [build_environment_catalog]. unfold extend_environment_catalog.
 destruct (ind.(inductive_mind) == name); [|exact IH].
 destruct (environment_source ind u uniform) as [source|] eqn:found; [|discriminate].
 intro result. now apply (environment_source_recorded ind u uniform source).
Qed.
Definition environment_catalog := catalog_operators (build_environment_catalog (map fst Σ.1.(declarations))).
Lemma environment_catalog_exposes ind u uniform op : environment_catalog ind u uniform = Some op ->
 container_operator_exposes generic_reduction_abstraction Σ owner md ind u uniform op.
Proof. apply catalog_operators_expose. Qed.
Lemma environment_catalog_recorded ind u uniform op : environment_catalog ind u uniform = Some op ->
 recorded ind = Some uniform.
Proof.
 unfold environment_catalog, catalog_operators.
 destruct (build_environment_catalog (map fst Σ.1.(declarations)) ind u uniform) as [entry|] eqn:found;
 [|discriminate]. intro ok. now apply (build_environment_catalog_recorded (map fst Σ.1.(declarations)) ind u uniform entry).
Qed.
Definition environment_reopening := compositional_view_reopening generic_reduction_abstraction Σ owner md
 environment_catalog recorded.
Lemma environment_catalog_view_exposed v base :
 registered_active_view generic_reduction_abstraction Σ owner md environment_catalog base v ->
 forall heads shift, incl base heads ->
 nested_active_field_exposed heads
 (open_compositional_view generic_reduction_abstraction Σ owner md environment_catalog heads shift v).
Proof. apply open_compositional_view_exposed. exact environment_catalog_exposes. Qed.
End Catalog.

(* ---- run 212: merged from NestedCatalogShape.v ---- *)
Module NestedCatalogShape.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedCompositionalOpening MetaRocq.SetModel.Nested.NestedCompositionalOpening.NestedCompositionalShape MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedParameterViews.
Section Catalog.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body) (recorded : inductive -> option nat).
Lemma environment_catalog_nullary ind u uniform op : environment_catalog Σ owner md recorded ind u uniform = Some op ->
 container_operator_nullary generic_reduction_abstraction Σ owner md ind u uniform op.
Proof. apply catalog_operators_nullary. Qed.
Theorem environment_catalog_view_nullary v base :
 registered_active_view _ Σ owner md (environment_catalog Σ owner md recorded) base v ->
 forall heads shift, incl base heads ->
 nullary_expanded_field (open_compositional_view _ Σ owner md (environment_catalog Σ owner md recorded) heads shift v).
Proof. apply open_compositional_view_nullary. exact environment_catalog_nullary. Qed.
End Catalog.
End NestedCatalogShape.
