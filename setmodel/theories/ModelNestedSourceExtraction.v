(* Distributed under the terms of the MIT license. *)
(** Source extraction supplies the abstraction evidence used by the semantic
    constructor theorem. The conclusion preserves the actual constructor tag,
    supplied field values and result-index equations. This is a source/alias
    observation theorem, not yet a whole-block mutual fixed-point theorem. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst PCUICContextSubst PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedConstructorAbstraction
 NestedSourceExtraction NestedCompositionalOpening NestedGenericPositivity.
Module ModelNestedSourceExtraction (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedConstructorAbstraction.ModelNestedConstructorAbstraction Z C.
Import L.
Set Default Goal Selector "!".
(** For the exact structural reader, abstraction needs no conversion-soundness
    hypothesis: the self prefix is literally the parameter variable. *)
Lemma source_recipe_interpretation recipe self marker g v root : forall depth E,
 source_recipe_foreign marker.(inductive_mind) recipe -> E depth ≡ root 0 ->
 interp g v E (source_recipe_original recipe self depth) ≡
 interp (nested_marker_env g marker self [] [tRel 0] root) v E
   (source_recipe_abstracted recipe marker depth).
Proof.
 induction recipe; intros depth E foreign prefix; cbn.
 - reflexivity.
 - rw !eqb_refl. cbn. apply fequal. apply fequal2; [exact prefix|reflexivity].
 - destruct (andb_prop _ _ foreign) as [name child]. cbn [nested_marker_env g_ind].
   destruct (ind == marker) eqn:same.
   + apply eqb_eq in same. subst ind. rw eqb_refl in name. discriminate.
   + cbn. apply fequal. apply fequal2; [now apply IHrecipe|reflexivity].
Qed.
Lemma source_constructor_original_shape fields self : forall depth,
 nested_constructor_telescope self (source_constructor_original fields self depth).
Proof. induction fields; intro depth; cbn; constructor; auto. Qed.
Lemma source_constructor_abstracted_shape fields marker : forall depth,
 nested_constructor_telescope marker (source_constructor_abstracted fields marker depth).
Proof. induction fields; intro depth; cbn; constructor; auto. Qed.
Lemma source_constructor_structural_observation fields self marker g v root : forall depth E values indices,
 source_constructor_foreign marker.(inductive_mind) fields -> E depth ≡ root 0 ->
 nested_constructor_observation g v E (source_constructor_original fields self depth) values (root 0 :: indices) ↔
 nested_constructor_observation (nested_marker_env g marker self [] [tRel 0] root) v E
   (source_constructor_abstracted fields marker depth) values indices.
Proof.
 induction fields as [|field rest IH]; intros depth E values indices foreign prefix; cbn.
 - split; intros [empty result]; split; [exact empty| |exact empty|].
   + exact (fequal (@List.tl ZFSet) result).
   + apply fequal2; [exact prefix|exact result].
 - destruct (andb_prop _ _ foreign) as [first tail]. destruct values as [|x xs]; cbn; [split; exact (fun bad => bad)|].
   pose proof (source_recipe_interpretation field.(nsf_recipe) self marker g v root depth E first prefix) as domain.
   pose proof (IH (S depth) (scons x E) xs indices tail prefix) as body.
   split; intros [value remaining]; split.
   + exact (transpS (fun A => x ∈ A) domain value).
   + exact (fstS body remaining).
   + exact (transpS (fun A => x ∈ A) (sym domain) value).
   + exact (sndS body remaining).
Qed.
Lemma source_constructor_structural_instantiation fields self marker actual g v E values indices :
 source_constructor_foreign marker.(inductive_mind) fields -> no_ind_occ marker.(inductive_mind) actual ->
 nested_constructor_observation g v E (subst [actual] 0 (source_constructor_original fields self 0))
   values (interp g v E actual :: indices) ↔
 nested_constructor_observation
   (nested_marker_env g marker self [] [tRel 0] (subst_env g v [actual] 0 E)) v E
   (source_constructor_term fields marker [] actual 0) values indices.
Proof.
 intros foreign absent.
 pose proof (source_constructor_structural_observation fields self marker g v
   (subst_env g v [actual] 0 E) 0 (subst_env g v [actual] 0 E) values indices foreign (eqS_refl _)) as same.
 pose proof (nested_observation_substitution g v self _ (source_constructor_original_shape fields self 0)
   [actual] 0 E values (interp g v E actual :: indices)) as source.
 pose proof (nested_observation_substitution
   (nested_marker_env g marker self [] [tRel 0] (subst_env g v [actual] 0 E)) v marker _
   (source_constructor_abstracted_shape fields marker 0) [actual] 0 E values indices) as target.
 rw source_constructor_substitute in target.
 assert (args_absent : All (no_ind_occ marker.(inductive_mind)) [actual]) by (constructor; [exact absent|constructor]).
 pose proof (nested_marker_substitution_environment g marker self [] [tRel 0]
   (subst_env g v [actual] 0 E) v [actual] E args_absent) as environments.
 split; intro ready.
 - apply (sndS target). apply (nested_observation_environment _ _ _ _ _ _ _ environments).
   exact (fstS same (fstS source ready)).
 - apply (sndS source). apply (sndS same).
   apply (nested_observation_environment _ _ _ _ _ _ _ (fun i => sym (environments i))).
   exact (fstS target ready).
Qed.
Theorem structural_extracted_constructor_fits recorded kn md body k cd fields marker actual g v E values indices :
 context_assumptions md.(ind_params) = 1 ->
 closedu 0 (nested_constructor_source kn md body cd) ->
 read_source_constructor recorded (mkInd kn 0) 0 (nested_constructor_source kn md body cd) = Some fields ->
 source_constructor_foreign marker.(inductive_mind) fields -> no_ind_occ marker.(inductive_mind) actual ->
 genv_ok g -> nth_error body.(ind_ctors) k = Some cd ->
 tclosed (fun _ => true) 0 (List.rev md.(ind_params)) ->
 wfm (fun _ => true) #|md.(ind_params)| (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)) ->
 ctor_fits g (subst_instance_valuation [] v) md body [interp g v E actual] indices k values ↔
 nested_constructor_observation
   (nested_marker_env g marker (mkInd kn 0) [] [tRel 0] (subst_env g v [actual] 0 E)) v E
   (source_constructor_term fields marker [] actual 0) values indices.
Proof.
 intros count closed parsed foreign absent good found params_scoped source_scoped.
 assert (substituted : context_subst (subst_instance [] md.(ind_params)) [actual]
   (mk_ctx_subst (subst_instance [] md.(ind_params)) [actual])).
 { apply mk_ctx_subst_spec. rw context_assumptions_subst_instance count. reflexivity. }
 pose proof (nested_observation_instantiated_source g v [] md body kn k cd [actual] _ E values indices
   good found substituted params_scoped source_scoped) as fits.
 unfold nested_constructor_instance in fits. rw (closedu_subst_instance [] _ closed) in fits.
 destruct (read_source_constructor_sound recorded (mkInd kn 0) _ _ _ parsed) as [original _].
 rw original in fits.
 pose proof (source_constructor_structural_instantiation fields (mkInd kn 0) marker actual g v E values indices
   foreign absent) as observations.
 split; intro ready; [exact (fstS observations (sndS fits ready))|exact (fstS fits (sndS observations ready))].
Qed.
Section Body.
Context (g : genv).
Context (recorded : inductive -> option nat) (kn : kername) (md : mutual_inductive_body)
 (body : one_inductive_body) (templates : list (list nested_source_field)) (marker : inductive) (actual : term)
 (count : md.(ind_npars) = 1) (parameters : md.(ind_npars) = context_assumptions md.(ind_params))
 (parsed : read_source_templates recorded marker.(inductive_mind) (mkInd kn 0) md body body.(ind_ctors) = Some templates)
 (good : genv_ok g) (params_scoped : tclosed (fun _ => true) 0 (List.rev md.(ind_params)))
 (sources_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   wfm (fun _ => true) #|md.(ind_params)| (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)))
 (absent : no_ind_occ marker.(inductive_mind) actual).
Definition extracted_alias v E :=
 nested_marker_env g marker (mkInd kn 0) [] [tRel 0] (subst_env g v [actual] 0 E).
Definition extracted_targets := map (fun fields => source_constructor_term fields marker [] actual 0) templates.
Lemma extracted_body_constructor k cd fields :
 nth_error body.(ind_ctors) k = Some cd ->
 closedu 0 (nested_constructor_source kn md body cd) ->
 read_source_constructor recorded (mkInd kn 0) 0 (nested_constructor_source kn md body cd) = Some fields ->
 source_constructor_foreign marker.(inductive_mind) fields ->
 forall v E values indices,
 ctor_fits g (subst_instance_valuation [] v) md body [interp g v E actual] indices k values ↔
 nested_constructor_observation (extracted_alias v E) v E
 (source_constructor_term fields marker [] actual 0) values indices.
Proof.
 intros found closed read foreign v E values indices.
 apply (structural_extracted_constructor_fits recorded kn md body k cd fields marker actual g v E values indices).
 - congruence.
 - exact closed.
 - exact read.
 - exact foreign.
 - exact absent.
 - exact good.
 - exact found.
 - exact params_scoped.
 - exact (sources_scoped k cd found).
Qed.
Theorem extracted_constructor_values v E indices x :
 is_ctor_val g (subst_instance_valuation [] v) md body [interp g v E actual] indices x ↔
 nested_abstracted_constructor_values (extracted_alias v E) v E body extracted_targets indices x.
Proof.
 pose proof (read_source_templates_parsed _ _ _ _ _ _ _ parsed) as sources.
 split.
 - intros [k [values [value fits]]]. pose proof fits as lookup.
   unfold ctor_fits in lookup. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|destruct lookup].
   destruct (All2_nth_error_Some k cd sources found) as [fields [field_found [closed [read foreign]]]].
   exists k, values. split; [exact value|]. unfold extracted_targets. rw nth_error_map field_found. cbn.
   exact (fstS (extracted_body_constructor k cd fields found closed read foreign v E values indices) fits).
 - intros [k [values [value fits]]]. unfold extracted_targets in fits. rw nth_error_map in fits.
   destruct (nth_error templates k) as [fields|] eqn:found; cbn in fits; [|destruct fits].
   destruct (All2_nth_error_Some_r k fields sources found) as [cd [source_found [closed [read foreign]]]].
   exists k, values. split; [exact value|].
   exact (sndS (extracted_body_constructor k cd fields source_found closed read foreign v E values indices) fits).
Qed.
Theorem extracted_container_membership v E indices x :
 x ∈ ind_sem g md body [] v ([interp g v E actual] ++ indices) ↔
 nested_abstracted_constructor_values (extracted_alias v E) v E body extracted_targets indices x.
Proof.
 pose proof (extracted_constructor_values v E indices x) as observed.
 assert (parameter_count : #|[interp g v E actual]| = md.(ind_npars)) by (cbn; congruence).
 split.
 - intro member. exact (fstS observed (ind_sem_elim g md body [] v _ indices x parameter_count member)).
 - intro member. destruct (sndS observed member) as [k [values [value fits]]].
   pose proof (ind_sem_intro g md body k [] v _ indices values parameter_count fits) as node.
   unfold ctor_sem in node. rw -parameter_count skipn_all_app in node.
   exact (transpS (fun y => y ∈ ind_sem g md body [] v ([interp g v E actual] ++ indices)) (sym value) node).
Qed.
End Body.
End ModelNestedSourceExtraction.
