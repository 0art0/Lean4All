(* Distributed under the terms of the MIT license. *)
(** Structural invariants needed to reflect generic opening certificates back
    into PCUIC. These apply before any typing of the symbolic copy head. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICClosed PCUICLiftSubst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import NestedUniformInstantiation.
From Stdlib Require Import ssreflect ssrbool Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_saturated_context_prefix signature (Γ : context) n :
 test_context (nested_head_saturated signature) Γ ->
 test_context (nested_head_saturated signature) (firstn n Γ).
Proof.
 induction Γ as [|d Γ ih] in n |- *; destruct n; cbn; try easy.
 move/andP=> [tail head]. apply/andP; split; [now apply ih|exact head].
Qed.

Lemma nested_uniform_source_saturated signature nrec params s abstracted :
 test_context (nested_head_saturated signature) (smash_context [] params) ->
 nested_head_saturated signature abstracted ->
 nested_head_saturated signature (nested_uniform_source nrec params s abstracted).
Proof.
 intros parameters source. unfold nested_uniform_source.
 rw nested_telescope_saturation. apply/andP; split; [|exact source].
 now apply nested_saturated_context_prefix.
Qed.

Lemma nested_uniform_source_telescope marker nrec params s abstracted :
 nested_constructor_telescope marker abstracted ->
 nested_constructor_telescope marker (nested_uniform_source nrec params s abstracted).
Proof. intro shape. apply nested_constructor_telescope_products. exact shape. Qed.

Theorem nested_uniform_callback_invariants signature marker u nrec actual params s abstracted depth :
 #|actual| = context_assumptions params -> nrec <= #|actual| ->
 closedn_ctx 0 (smash_context [] params) -> closedn #|actual| abstracted ->
 forallb (closedn depth) (firstn nrec actual) ->
 test_context (nested_head_saturated signature) (smash_context [] params) ->
 nested_head_saturated signature abstracted ->
 forallb (nested_head_saturated signature) (firstn nrec actual) ->
 nested_constructor_telescope marker abstracted ->
 let result := it_mkProd_or_LetIn (nested_uniform_context u nrec actual params)
   s@[u] (nested_uniform_instance u nrec actual abstracted) in
 closedn depth result * nested_head_saturated signature result *
 nested_constructor_telescope marker result.
Proof.
 intros count bound context_scope source_scope arguments_scope parameters source arguments shape.
 cbn zeta. rw -(nested_uniform_source_instance u nrec actual params s abstracted count).
 have prefix_count : #|firstn nrec actual| = nrec by (rw length_firstn; apply Nat.min_l; exact bound).
 have wrapped_scope : closedn nrec (nested_uniform_source nrec params s abstracted).
 { apply nested_uniform_source_scoped; rw ?smash_context_length -?count; assumption. }
 split; [split|].
 - unfold nested_constructor_instance. apply closedn_subst0; [now rw forallb_rev|].
   rw closedn_subst_instance List.length_rev prefix_count.
   eapply closed_upwards; [exact wrapped_scope|lia].
 - unfold nested_constructor_instance. apply nested_head_saturated_subst.
   + rw nested_head_saturated_instance. now apply nested_uniform_source_saturated.
   + now rw forallb_rev.
 - apply nested_constructor_instance_telescope. now apply nested_uniform_source_telescope.
Qed.

(* ---- run 211: merged from NestedUniformInstantiationTemplate.v ---- *)
(** Relate the executable generic-opening adapter to PCUIC prefix substitution.
    This is a syntax correspondence, not the still-required typing or positivity
    correspondence for the generic worker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConstructorReadback TemplateDirectInductive TemplateConversionFoundations TemplateNestedGenericPositivity.
From MetaRocq.SetModel Require Import NestedUniformInstantiation.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionFoundations.TemplateConversionTranslation.
Set Default Goal Selector "!".

Lemma nested_generic_source_readback md params nrec s abstracted :
 md.(Ast.Env.ind_params) = trans_local params ->
 nested_template_generic_source md nrec (trans abstracted) =
 trans (lift0 (#|smash_context [] params| - nrec)
   (nested_uniform_source nrec params s abstracted)).
Proof.
 intro parameters. unfold nested_template_generic_source, nested_uniform_source.
 rw parameters (direct_smash_context_trans [] params) trans_lift.
 unfold trans_local. rw length_map firstn_map.
 rw (template_products_trans _ s _). reflexivity.
Qed.

Theorem nested_generic_callback_readback md params nrec u actual s abstracted :
 md.(Ast.Env.ind_params) = trans_local params ->
 #|actual| = context_assumptions params ->
 Ast.subst0 (List.rev (map trans actual))
   (nested_template_generic_source md nrec (trans abstracted))@[u] =
 trans (it_mkProd_or_LetIn (nested_uniform_context u nrec actual params) s@[u]
   (nested_uniform_instance u nrec actual abstracted)).
Proof.
 intros parameters count.
 rw (nested_generic_source_readback md params nrec s abstracted parameters).
 rw -trans_subst_instance -map_rev. rw -trans_subst.
 replace (#|smash_context [] params| - nrec) with #|skipn nrec actual|
   by (rw length_skipn smash_context_length count; reflexivity).
 change (trans (nested_constructor_instance u actual
   (lift #|skipn nrec actual| 0 (nested_uniform_source nrec params s abstracted))) =
   trans (it_mkProd_or_LetIn (nested_uniform_context u nrec actual params) (subst_instance u s)
     (nested_uniform_instance u nrec actual abstracted))).
 rw nested_uniform_padded_instance (nested_uniform_source_instance u nrec actual params s abstracted count).
 reflexivity.
Qed.

(* ---- run 211: merged from NestedTypedGenericFieldReadback.v ---- *)
(** Typed readback of generic constructor inspection. Only the original
    container source is typed; the symbolic copy is handled structurally. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICCaseInstantiation PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateNestedPositivityReflection PCUICNestedPositivitySyntax PCUICNestedPositivityTransport PCUICNestedPositivityAbstraction.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
Local Open Scope type_scope.
Set Default Goal Selector "!".
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedChecker TemplateNestedPositivityTypedGenericSoundness TemplateNestedPositivitySoundness PCUICNestedPositivityTransport TemplateDirectKernelEnvironment.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SetModel Require Import NestedUniformInstantiation NestedGenericPositivity.
Section GenericReadback.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) {hretroW:RetroknowledgeWellformed Σ} (kernel:direct_kernel_assumptions)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).

Lemma nested_typed_generic_field_reflect signature name container body cd rawmd marker nrec raw_output u actual (Γ:context) T s
 (models:nested_signature_models Σ signature)
 (block:trans_minductive_body name container=Some rawmd)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 {ind other}(declared:declared_inductive Σ.1 ind container other)(named:ind.(inductive_mind)=name)
 (owner_count:signature(mkInd name 0) None=Some(ind_realargs body))
 (marker_missing:signature(mkInd marker 0) None=None)
 (length_actual:#|firstn container.(ind_npars) actual|=#|smash_context [] container.(ind_params)|)
 (bounded:nrec<=container.(ind_npars))
 (actual_saturated:forallb(nested_head_saturated signature) actual)
 (closed_arguments:forallb(closedn #|Γ|) actual)
 (typed:(Σ.1,container.(ind_universes)) ⨾ smash_context [] container.(ind_params) ⊢
   nested_constructor_source name container body cd : T)
 (original:nested_typed_generic_abstraction declarations (nested_positivity_environment_of Σ.1) (mkInd name 0) (mkInd marker 0) rawmd nrec
   (nested_template_source (mkInd name 0) rawmd
     (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd)) raw_output) :
 ∥ ∑ abstracted,
   comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) (mkInd marker 0) (abstract_ind_instance container) nrec
     (firstn nrec (to_extended_list(smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
   let result := it_mkProd_or_LetIn
     (nested_uniform_context u nrec (firstn container.(ind_npars) actual) container.(ind_params))
     s@[u]
     (nested_uniform_instance u nrec (firstn container.(ind_npars) actual) abstracted) in
   (trans result=Ast.subst0 (List.rev(firstn rawmd.(Ast.Env.ind_npars) (map trans actual)))
      raw_output@[u]) *
   closedn #|Γ| result *
   nested_head_saturated (nested_signature_add signature (mkInd marker 0) (ind_realargs body-nrec)) result *
   nested_constructor_telescope (mkInd marker 0) result ∥.
Proof.
 destruct original as [raw_abstracted [original output]]. subst raw_output.
 destruct(nested_translated_block_data _ _ _ block) as [params [universes npars]].
 destruct(nested_original_typed_abstraction_reflect wfΣ kernel declarations translated
   name container body cd rawmd (mkInd marker 0) nrec raw_abstracted T block
   (eq_sym parameters) declared named typed original) as [[abstracted [abstraction_here erased]]].
 pose(target_signature:=nested_signature_add signature (mkInd marker 0) (ind_realargs body-nrec)).
 have extends : nested_signature_extension signature target_signature
   by (apply nested_signature_add_extends; exact marker_missing).
 have source_models : nested_signature_models (Σ.1,container.(ind_universes)) signature by exact models.
 have target_models : nested_signature_models (Σ.1,container.(ind_universes)) target_signature
   by (eapply nested_signature_models_extension; eassumption).
 have source_sat : nested_head_saturated signature (nested_constructor_source name container body cd).
 { exact(env_prop_typing typing_head_saturation (Σ.1,container.(ind_universes)) wfΣ _ _ _ typed signature source_models). }
 have abstracted_sat : nested_head_saturated target_signature abstracted.
 { exact (nested_comparison_head_saturated (convSpec0 typing)
     (Σ:=(Σ.1,container.(ind_universes))) wfΣ signature source_models
     (mkInd name 0) (mkInd marker 0) (abstract_ind_instance container) nrec
     (ind_realargs body) owner_count marker_missing _ _ _ _ abstraction_here source_sat). }
 have params_sat : test_context (nested_head_saturated target_signature) (smash_context [] container.(ind_params)).
 { exact(env_prop_wf_local typing_head_saturation (Σ.1,container.(ind_universes)) wfΣ _ (typing_wf_local typed) target_signature target_models). }
 have count : #|firstn container.(ind_npars) actual|=context_assumptions container.(ind_params)
   by now rw length_actual smash_context_length.
 have scoped : closedn #|firstn container.(ind_npars) actual| abstracted.
 { eapply nested_comparison_abstraction_closed; [exact abstraction_here|].
   rw length_actual. exact(subject_closed (Σ:=(Σ.1,container.(ind_universes))) (wfΣ:=wfΣ) typed). }
 have context_scope : closedn_ctx 0 (smash_context [] container.(ind_params)).
 { exact(closed_wf_local (Σ:=(Σ.1,container.(ind_universes))) wfΣ (typing_wf_local typed)). }
 have args_scope : forallb (closedn #|Γ|) (firstn nrec (firstn container.(ind_npars) actual))
   by (apply All_forallb,All_firstn,All_firstn; now apply forallb_All).
 have args_sat : forallb (nested_head_saturated target_signature) (firstn nrec (firstn container.(ind_npars) actual)).
 { apply All_forallb,All_firstn,All_firstn. apply forallb_All in actual_saturated.
   eapply All_impl; [exact actual_saturated|].
   intros t sat. exact(nested_head_saturated_extension _ _ extends _ sat). }
 have shape : nested_constructor_telescope (mkInd marker 0) abstracted.
 { eapply nested_comparison_abstraction_telescope; [exact abstraction_here|apply nested_constructor_source_telescope]. }
 have bound : nrec<=#|firstn container.(ind_npars) actual| by (rw count -parameters; exact bounded).
 destruct(nested_uniform_callback_invariants target_signature (mkInd marker 0) u nrec
   (firstn container.(ind_npars) actual) container.(ind_params) s abstracted #|Γ|
   count bound context_scope scoped args_scope params_sat abstracted_sat args_sat shape)
   as [[result_scope result_sat] result_shape].
 apply sq. exists abstracted. split; [exact abstraction_here|].
 repeat split; try assumption.
 rw -(nested_generic_callback_readback rawmd container.(ind_params) nrec u
   (firstn container.(ind_npars) actual) s abstracted params count).
 rw erased -firstn_map npars. reflexivity.
Qed.
End GenericReadback.

(* ---- run 211: merged from NestedTypedGenericReflection.v ---- *)
(** Recursive readback keeps the generic policy at every nested opening. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICCaseInstantiation PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateNestedPositivityReflection PCUICNestedPositivitySyntax PCUICNestedPositivityTransport PCUICNestedPositivityAbstraction.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
Local Open Scope type_scope.
Set Default Goal Selector "!".
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateNestedGenericPositivity.
From Partial Require Import Util Partial PFix.
From MetaRocq.SetModel Require Import NestedGenericPositivity.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedGeneric TemplateNestedPositivityTypedChecker TemplateNestedPositivityTypedGenericSoundness TemplateDirectKernelEnvironment.
Section GenericReflection.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) {hretroW:RetroknowledgeWellformed Σ} (kernel:direct_kernel_assumptions)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername) (md:mutual_inductive_body).
Let instance:=abstract_ind_instance md.
Let arities:=map ind_realargs md.(ind_bodies).
Lemma typed_generic_positive_argument_core heads Γ t :
 typed_generic_positive_argument Σ kn md heads Γ (source_surface_core t) ->
 typed_generic_positive_argument Σ kn md heads Γ t.
Proof. induction t; cbn [source_surface_core]; try (intro h; exact h); intro h;
 first [apply gpa_up; apply IHt; exact h|apply gpa_upA; apply IHt2; exact h]. Qed.
(** A positive end of a chain of root peels and steps makes its source
    positive: a peel is read through by [gpa_up], a step by [gpa_reduction]. *)
Lemma typed_generic_positive_argument_peel heads Γ t u :
 positivity_peel_reduction Σ Γ t u ->
 typed_generic_positive_argument Σ kn md heads Γ u ->
 typed_generic_positive_argument Σ kn md heads Γ t.
Proof.
 induction 1 as [x|s0 s1 A v chain ih|x y v first chain ih]; intro positive.
 - exact positive.
 - apply gpa_up. exact(ih positive).
 - eapply gpa_reduction; [exact(pos_red_step _ _ _ _ _ first (pos_red_refl _ _ _))|exact(ih positive)].
Qed.
Fixpoint nested_typed_generic_argument_reflect heads rec depth raw
 (checked:nested_typed_generic_raw_argument declarations (nested_positivity_environment_of Σ.1) kn instance arities heads rec depth raw) {struct checked} :
 forall (Γ:context) t signature, #|Γ|=depth -> trans t=raw -> closedn #|Γ| t ->
 nested_head_saturated signature t -> nested_symbolic_signature Σ kn md heads signature ->
 All(fun h:nesting_head=>h.1.(inductive_mind)<>kn) heads ->
 ∥ typed_generic_positive_argument Σ kn md heads Γ t ∥
with nested_typed_generic_container_reflect heads rec depth head u reduce raw
 (checked:nested_typed_generic_raw_constructor declarations (nested_positivity_environment_of Σ.1) kn instance arities heads rec depth head u reduce raw) {struct checked} :
 forall (Γ:context) t signature, #|Γ|=depth -> trans t=raw -> closedn #|Γ| t ->
 nested_head_saturated signature t -> nested_symbolic_signature Σ kn md heads signature ->
 All(fun h:nesting_head=>h.1.(inductive_mind)<>kn) heads ->
 nested_constructor_telescope head t -> ∥ typed_generic_positive_container Σ kn md heads Γ head u t ∥.
Proof.
 - destruct checked as
   [heads rec depth raw absent|heads rec depth na A B absent body|heads rec depth na b A B body|
    heads rec depth raw ind u args shape member absent|heads rec depth raw args ind u shape accepted absent|
    heads rec depth raw next step rest|heads rec depth raw ind u args rawmd rawbody marker nrec shape lookup opening captures fresh prefix fields];
   intros Γ t signature length erased closed saturated valid active; subst depth.
   + apply sq,gpa_closed. apply nested_field_absent; [exact closed|].
     unfold nested_template_absent in absent. apply andb_and in absent as [_ absent]. now rw erased.
   + destruct(template_trans_product_inv _ _ _ _ erased) as [sa [sb [domain [codomain [[same domain_erased] body_erased]]]]].
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     rw same in closed_core saturated_core. clear closed saturated.
     rename closed_core into closed, saturated_core into saturated.
     cut(∥ typed_generic_positive_argument Σ kn md heads Γ (source_surface_core t) ∥);
       [intros [core]; exact(sq(typed_generic_positive_argument_core _ _ _ core))|rw same].
     cbn[closedn] in closed. apply andb_and in closed as [domain_closed body_closed].
     cbn[nested_head_saturated] in saturated. apply andb_and in saturated as [domain_sat body_sat].
     destruct(nested_typed_generic_argument_reflect _ _ _ _ body (Γ,,vass na sa domain) codomain signature eq_refl body_erased body_closed body_sat valid active) as [positive].
     apply sq. eapply gpa_product; [|exact positive]. apply nested_field_absent; [exact domain_closed|].
     unfold nested_template_absent in absent. apply andb_and in absent as [_ absent]. now rw domain_erased.
   + destruct(nested_trans_let_inv _ _ _ _ _ (source_surface_core_not_lift t) (eq_trans (template_trans_source_surface_core t) erased)) as [sa [value [domain [bodyterm [cache [[[same value_erased] domain_erased] body_erased]]]]]].
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     rw same in closed_core saturated_core. clear closed saturated.
     rename closed_core into closed, saturated_core into saturated.
     cut(∥ typed_generic_positive_argument Σ kn md heads Γ (source_surface_core t) ∥);
       [intros [core]; exact(sq(typed_generic_positive_argument_core _ _ _ core))|rw same].
     destruct(nested_field_substitution_valid _ _ _ _ _ _ _ _ closed saturated) as [next_closed next_sat].
     assert(next_erased:trans(subst10 value bodyterm)=Ast.subst0 [b] B).
     { rw trans_subst body_erased. cbn. now rw value_erased. }
     destruct(nested_typed_generic_argument_reflect _ _ _ _ body Γ _ signature eq_refl next_erased next_closed next_sat valid active) as [positive].
     apply sq. now apply gpa_let.
   + destruct(All_In _ _ _ member active) as [different]. apply sq,gpa_closed.
     eapply nested_active_head_closed; [exact closed|now rw erased|exact different|exact absent].
   + rw -erased in shape,accepted.
     destruct(nested_recursive_field_readback _ _ _ _ _ _ _ _ _ valid saturated shape accepted)
       as [body [actual [[[selected univ] same] arguments]]]. subst u.
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     rw same in closed_core saturated_core. clear closed saturated.
     rename closed_core into closed, saturated_core into saturated.
     cut(∥ typed_generic_positive_argument Σ kn md heads Γ (source_surface_core t) ∥);
       [intros [core]; exact(sq(typed_generic_positive_argument_core _ _ _ core))|rw same].
     cbn[closedn] in closed. apply sq. eapply gpa_recursive with(body:=body); [| |exact selected].
     * cbn[nested_head_saturated] in saturated. apply andb_and in saturated as [count _].
       assert(found:signature ind None=Some(ind_realargs body)).
       { destruct selected as [owner chosen]. destruct ind as [ownerName idx]; cbn in owner,chosen |- *.
         subst ownerName. exact(nested_symbolic_current valid idx body chosen). }
       unfold nested_head_count in count. rw found in count. now apply Nat.eqb_eq in count.
     * eapply All_impl; [apply nested_field_arguments_absent; [exact closed|now rw arguments]|intros ? []; assumption].
   + rw -erased in step.
     destruct(nested_positivity_reduct_reflect wfΣ translated signature (nested_symbolic_models valid) t Γ next saturated step)
       as [[middle [result [[[chain _] last] result_erased]]]].
     pose proof(positivity_peel_closed Σ _ _ _ chain _ closed) as middle_closed.
     pose proof(positivity_peel_saturated wfΣ signature (nested_symbolic_models valid) _ _ _ chain saturated) as middle_sat.
     pose proof(positivity_step_closed _ _ _ _ last _ middle_closed) as result_closed.
     pose proof(nested_head_saturated_step wfΣ signature (nested_symbolic_models valid) _ _ _ last middle_sat) as result_sat.
     destruct(nested_typed_generic_argument_reflect _ _ _ _ rest Γ result signature eq_refl result_erased result_closed result_sat valid active) as [positive].
     apply sq. apply(typed_generic_positive_argument_peel _ _ _ _ chain).
     eapply gpa_reduction; [exact(pos_red_step _ _ _ _ _ last (pos_red_refl _ _ _))|exact positive].
   + rw -erased in shape.
     destruct(nested_foreign_field_readback wfΣ translated signature (nested_symbolic_models valid)
       kn #|Γ| t ind u args rawmd rawbody saturated shape lookup opening)
       as [container [body [actual [[[[declared block] body_translated] same] arguments]]]].
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     rw same in closed_core saturated_core. clear closed saturated.
     rename closed_core into closed, saturated_core into saturated.
     cut(∥ typed_generic_positive_argument Σ kn md heads Γ (source_surface_core t) ∥);
       [intros [core]; exact(sq(typed_generic_positive_argument_core _ _ _ core))|rw same].
     clear erased shape.
     destruct(nested_translated_block_data _ _ _ block) as [params [abstract_instance npars]].
     pose proof opening as opened. unfold nested_raw_open_valid in opened. cbn zeta in opened.
     apply andb_and in opened as [opened raw_closed]. apply andb_and in opened as [opened suffix].
     apply andb_and in opened as [opened independent]. apply andb_and in opened as [opened full_count].
     apply andb_and in opened as [opened parameters]. apply andb_and in opened as [opened foreign].
     apply andb_and in opened as [single index]. apply Nat.eqb_eq in index,parameters,full_count.
     apply ReflectEq.neqb in foreign.
     destruct ind as [name idx]; cbn in index; subst idx.
     assert(single_source:container.(ind_bodies)=[body]).
     { pose proof(template_translated_block_length _ _ _ block) as dimensions.
       assert(raw_length:#|rawmd.(Ast.Env.ind_bodies)|=1).
       { destruct rawmd.(Ast.Env.ind_bodies) as [|a [|b rest]]; cbn in single |- *; try discriminate; reflexivity. }
       rw raw_length in dimensions. pose proof(proj2 declared) as present.
       change (nth_error container.(ind_bodies) 0=Some body) in present.
       destruct container.(ind_bodies) as [|a [|b rest]]; cbn in dimensions,present |- *; try lia.
       now injection present as <-. }
     rw npars params trans_context_assumptions in parameters.
     assert(index_guard:nested_indices_nonrecursive kn u container.(ind_params)
       (firstn container.(ind_npars) actual) body).
     { rw nested_indices_nonrecursive_trans -firstn_map.
       rw npars params (template_translated_indices _ _ _ _ _ _ body_translated) -arguments in independent.
       exact independent. }
     assert(actual_arity:#|actual|=ind_realargs body).
     { rw -(length_map trans actual) arguments (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared) -parameters.
       rw npars (template_translated_indices _ _ _ _ _ _ body_translated) trans_context_assumptions in full_count.
       exact full_count. }
     pose proof(nested_template_uniform_bound_parameters rawmd)as count_bound.
     pose proof prefix as bounds. apply in_seq in bounds. destruct bounds as [lower upper].
     assert(bounded:nrec<=container.(ind_npars)) by (rw -npars; lia).
     pose proof(nested_template_prefix_suffix_monotone _ _ _ _ _ lower suffix) as tail_absent.
     assert(closed_arguments:forallb(closedn #|Γ|) actual) by exact closed.
     assert(absent_arguments:All(fun occurrence_term => Box(no_block_occ kn Γ occurrence_term))(skipn nrec actual)).
     { apply nested_field_arguments_absent; [now apply forallb_skipn|]. now rw -skipn_map arguments. }
     assert(actual_fresh:nested_template_freshb declarations kn marker heads (map trans actual)
        (map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors))) by now rw arguments.
     destruct(nested_selected_fresh_readback translated _ _ _ _ _ actual_fresh)
       as [[[missing current] head_fresh] argument_fresh].
     assert(marker_missing:signature(mkInd marker 0) None=None)
       by exact(nested_symbolic_missing valid marker missing current head_fresh).
     let target := constr:(nested_signature_add signature (mkInd marker 0) (ind_realargs body-nrec)) in
       pose(target_signature:=target).
     pose proof(nested_symbolic_extend _ _ _ _ _ _ u (ind_realargs body-nrec) valid missing current head_fresh) as extended.
     change (nested_symbolic_signature Σ kn md ((mkInd marker 0,u)::heads) target_signature) in extended.
     assert(target_active:All(fun h:nesting_head=>h.1.(inductive_mind)<>kn) ((mkInd marker 0,u)::heads))
       by (constructor; [exact current|exact active]).
     assert(owner_count:signature(mkInd name 0) None=Some(ind_realargs body))
       by exact(nested_declared_signature_count wfΣ signature (nested_symbolic_models valid) _ _ _ declared).
     assert(actual_saturated:forallb(nested_head_saturated signature) actual).
     { cbn[nested_head_saturated] in saturated. now apply andb_and in saturated as [_ saturated]. }
     pose proof(nested_declared_body_sources_typed (wfΣ:=wfΣ) name container body declared) as source_types.
     assert(source_order:map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors)=
       map(fun cd=>nested_template_source (mkInd name 0) rawmd
         (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd)) body.(ind_ctors)).
     { rw(template_translated_inductive_constructors _ _ _ _ _ _ body_translated) map_map single_source. reflexivity. }
     assert(length_actual:#|firstn container.(ind_npars) actual|=#|smash_context [] container.(ind_params)|).
     { rw length_firstn smash_context_length -parameters. apply Nat.min_l.
       rw actual_arity (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared) -parameters. cbn. lia. }
     assert(source_models:nested_signature_models (Σ.1,container.(ind_universes)) signature)
       by exact(nested_symbolic_models valid).
     pose proof(template_completed_environment_view wfΣ declarations translated) as view.
     pose proof(nested_template_environment_view_universes Σ container.(ind_universes) declarations view) as source_view.
     assert(interpreted:∥ All (fun cd => ∑ abstracted,
       comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) (mkInd name 0) (mkInd marker 0) (abstract_ind_instance container) nrec
         (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
         (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
       typed_generic_positive_container Σ kn md ((mkInd marker 0,u)::heads) Γ (mkInd marker 0) u
         (nested_generic_constructor_instance u nrec actual container body abstracted)) body.(ind_ctors) ∥).
     { revert source_order source_types.
       generalize body.(ind_ctors) as constructors.
       revert fields.
       generalize (map (nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors)) as sources.
       intros sources fields0. revert sources fields0.
       fix traverse 2.
       intros sources fields0 constructors order typed_sources.
       destruct fields0 as [|source sources [raw_abstracted [abstracts child]] remaining].
       - destruct constructors; [apply sq;constructor|discriminate order].
       - destruct constructors as [|cd constructors]; [discriminate order|].
         change (source::sources =
           nested_template_source (mkInd name 0) rawmd (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd) ::
           map (fun c=>nested_template_source (mkInd name 0) rawmd (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) c)) constructors) in order. injection order as source_equal tail_equal.
         destruct(nested_all_uncons typed_sources) as [[T typed] typed_tail].
         pose proof abstracts as original.
         rw source_equal in original.
         destruct(nested_typed_generic_field_reflect wfΣ kernel declarations translated signature name container body cd rawmd marker nrec raw_abstracted u actual (Γ:context) T body.(ind_sort)
           (nested_symbolic_models valid) block parameters declared eq_refl owner_count marker_missing length_actual bounded actual_saturated closed_arguments typed original)
           as [[abstracted [abstraction_here [[[field_erased field_closed] field_sat] field_shape]]]].
         rw arguments in field_erased.
         destruct(nested_typed_generic_container_reflect _ _ _ _ _ _ _ child Γ _ target_signature eq_refl field_erased field_closed field_sat extended target_active field_shape) as [positive].
         destruct(traverse sources remaining constructors tail_equal typed_tail) as [tail].
         apply sq. constructor; [exists abstracted;split;assumption|exact tail]. }
     destruct interpreted as [interpreted]. apply sq.
     eapply gpa_nested with (container:=container) (body:=body) (nrec:=nrec) (selected:=marker);
       try eassumption; try reflexivity.
     eapply All_impl; [exact absent_arguments|intros ? []; assumption].
 - destruct checked as
   [heads rec depth head u reduce raw args erased_head absent|
    heads rec depth head u reduce na A B domain body|
    heads rec depth head u reduce na b A B body|
    heads rec depth head u raw next step rest];
   intros Γ t signature length erased closed saturated valid active telescope; subst depth.
   + rw -erased in erased_head.
     destruct(nested_telescope_conclusion_readback _ _ _ _ _ telescope erased_head) as [actual [same arguments]]. subst t.
     apply sq,gpc_conclusion. eapply All_impl; [apply nested_field_arguments_absent; [exact closed|now rw arguments]|intros ? []; assumption].
   + assert(plain:source_surface_core t=t) by (destruct telescope; reflexivity).
     destruct(template_trans_product_inv _ _ _ _ erased) as [sa [sb [A' [B' [[same domain_erased] body_erased]]]]]. rw plain in same. subst t.
     cbn[closedn] in closed. apply andb_and in closed as [domain_closed body_closed].
     cbn[nested_head_saturated] in saturated. apply andb_and in saturated as [domain_sat body_sat].
     assert(body_shape:nested_constructor_telescope head B') by now inversion telescope.
     destruct(nested_typed_generic_argument_reflect _ _ _ _ domain Γ A' signature eq_refl domain_erased domain_closed domain_sat valid active) as [domain_positive].
     destruct(nested_typed_generic_container_reflect _ _ _ _ _ _ _ body (Γ,,vass na sa A') B' signature eq_refl body_erased body_closed body_sat valid active body_shape) as [body_positive].
     apply sq. now apply gpc_product.
   + destruct(nested_trans_let_inv t _ _ _ _ ltac:(destruct telescope; exact I) erased) as [sa [value [A' [B' [cache [[[same value_erased] domain_erased] body_erased]]]]]]. subst t.
     destruct(nested_field_substitution_valid _ _ _ _ _ _ _ _ closed saturated) as [next_closed next_sat].
     assert(next_erased:trans(subst10 value B')=Ast.subst0 [b] B).
     { rw trans_subst body_erased. cbn. now rw value_erased. }
     assert(next_shape:nested_constructor_telescope head(subst10 value B')).
     { apply nested_constructor_telescope_subst. now inversion telescope. }
     destruct(nested_typed_generic_container_reflect _ _ _ _ _ _ _ body Γ _ signature eq_refl next_erased next_closed next_sat valid active next_shape) as [positive].
     apply sq. now apply gpc_let.
   + rw -erased in step.
     destruct(nested_positivity_reduct_reflect wfΣ translated signature (nested_symbolic_models valid) t Γ next saturated step)
       as [[middle [result [[[chain _] last] result_erased]]]].
     pose proof(positivity_peel_closed Σ _ _ _ chain _ closed) as middle_closed.
     pose proof(positivity_peel_saturated wfΣ signature (nested_symbolic_models valid) _ _ _ chain saturated) as middle_sat.
     pose proof(positivity_step_closed _ _ _ _ last _ middle_closed) as result_closed.
     pose proof(nested_head_saturated_step wfΣ signature (nested_symbolic_models valid) _ _ _ last middle_sat) as result_sat.
     pose proof(positivity_reduction_snoc _ _ _ _ (positivity_peel_telescope _ _ _ _ chain telescope) last) as reduces.
     assert(result_shape:nested_constructor_telescope head result) by (eapply nested_constructor_telescope_reduction; eassumption).
     destruct(nested_typed_generic_container_reflect _ _ _ _ _ _ _ rest Γ result signature eq_refl result_erased result_closed result_sat valid active result_shape) as [positive].
     apply sq. eapply gpc_reduction; [exact reduces|exact positive].
Defined.
Lemma nested_typed_generic_constructor_reflect i heads rec depth head u reduce raw
 (checked:nested_typed_generic_raw_constructor declarations (nested_positivity_environment_of Σ.1) kn instance arities heads rec depth head u reduce raw) :
 heads=[] -> head=mkInd kn i -> u=instance -> reduce=false ->
 forall (Γ:context) t signature, #|Γ|=depth -> trans t=raw -> closedn #|Γ| t ->
 nested_head_saturated signature t -> nested_symbolic_signature Σ kn md [] signature ->
 nested_constructor_telescope (mkInd kn i) t -> ∥ typed_generic_positive_constructor Σ kn md i Γ t ∥.
Proof.
 revert heads rec depth head u reduce raw checked. fix outer 8.
 intros heads rec depth head u reduce raw checked.
 destruct checked as
   [heads rec depth head u reduce raw args erased_head absent|
    heads rec depth head u reduce na A B domain body|
    heads rec depth head u reduce na b A B body|
    heads rec depth head u raw next step rest];
   intros heads_equal head_equal instance_equal reduce_equal;
   try discriminate; subst heads head u reduce;
   intros Γ t signature length erased closed saturated valid telescope; subst depth.
 - rw -erased in erased_head.
   destruct(nested_telescope_conclusion_readback _ _ _ _ _ telescope erased_head) as [actual [same arguments]]. subst t.
   apply sq,gpc_outer_conclusion. eapply All_impl; [apply nested_field_arguments_absent; [exact closed|now rw arguments]|intros ? []; assumption].
 - assert(plain:source_surface_core t=t) by (destruct telescope; reflexivity).
     destruct(template_trans_product_inv _ _ _ _ erased) as [sa [sb [A' [B' [[same domain_erased] body_erased]]]]]. rw plain in same. subst t.
   cbn[closedn] in closed. apply andb_and in closed as [domain_closed body_closed].
   cbn[nested_head_saturated] in saturated. apply andb_and in saturated as [domain_sat body_sat].
   assert(body_shape:nested_constructor_telescope (mkInd kn i) B') by now inversion telescope.
   destruct(nested_typed_generic_argument_reflect _ _ _ _ domain Γ A' signature eq_refl domain_erased domain_closed domain_sat valid All_nil) as [domain_positive].
   destruct(outer _ _ _ _ _ _ _ body eq_refl eq_refl eq_refl eq_refl (Γ,,vass na sa A') B' signature eq_refl body_erased body_closed body_sat valid body_shape) as [body_positive].
   apply sq. now apply gpc_outer_product.
 - destruct(nested_trans_let_inv t _ _ _ _ ltac:(destruct telescope; exact I) erased) as [sa [value [A' [B' [cache [[[same value_erased] domain_erased] body_erased]]]]]]. subst t.
   destruct(nested_field_substitution_valid _ _ _ _ _ _ _ _ closed saturated) as [next_closed next_sat].
   assert(next_erased:trans(subst10 value B')=Ast.subst0 [b] B).
   { rw trans_subst body_erased. cbn. now rw value_erased. }
   assert(next_shape:nested_constructor_telescope (mkInd kn i)(subst10 value B')).
   { apply nested_constructor_telescope_subst. now inversion telescope. }
   destruct(outer _ _ _ _ _ _ _ body eq_refl eq_refl eq_refl eq_refl Γ _ signature eq_refl next_erased next_closed next_sat valid next_shape) as [positive].
   apply sq. now apply gpc_outer_let.
Qed.

Theorem template_nested_typed_generic_argument_reflected (Γ:context) t signature :
 closedn #|Γ| t -> nested_head_saturated signature t ->
 nested_symbolic_signature Σ kn md [] signature ->
 template_nested_typed_generic declarations (nested_positivity_environment_of Σ.1) kn instance arities (nt_argument [] None [] #|Γ| (trans t)) ↦ true ->
 ∥ typed_generic_positive_argument Σ kn md [] Γ t ∥.
Proof.
 intros closed saturated valid accepted.
 have execution := proj2 (computational_pfix_graph_iff _ _ _) accepted.
 destruct(nested_typed_generic_argument_raw_sound declarations (nested_positivity_environment_of Σ.1)
   kn instance arities [] None [] #|Γ| (trans t) execution) as [certificate].
 exact(nested_typed_generic_argument_reflect _ _ _ _ certificate Γ t signature eq_refl eq_refl
   closed saturated valid All_nil).
Qed.
Theorem template_nested_typed_generic_constructor_reflected i (Γ:context) t signature :
 closedn #|Γ| t -> nested_head_saturated signature t ->
 nested_symbolic_signature Σ kn md [] signature ->
 nested_constructor_telescope (mkInd kn i) t ->
 template_nested_typed_generic declarations (nested_positivity_environment_of Σ.1) kn instance arities
   (nt_constructor [] None [] #|Γ| (mkInd kn i) instance false (trans t)) ↦ true ->
 ∥ typed_generic_positive_constructor Σ kn md i Γ t ∥.
Proof.
 intros closed saturated valid shape accepted.
 have execution := proj2 (computational_pfix_graph_iff _ _ _) accepted.
 destruct(nested_typed_generic_constructor_raw_sound declarations (nested_positivity_environment_of Σ.1) kn instance arities
   [] None [] #|Γ| (mkInd kn i) instance false (trans t) execution) as [certificate].
 exact(nested_typed_generic_constructor_reflect i _ _ _ _ _ _ _ certificate
   eq_refl eq_refl eq_refl eq_refl Γ t signature eq_refl eq_refl
   closed saturated valid shape).
Qed.
End GenericReflection.
