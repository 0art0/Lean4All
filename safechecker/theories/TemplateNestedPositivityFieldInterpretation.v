(* Distributed under the terms of the MIT license. *)
(** Raw accepted field certificates imply PCUIC nested positivity. Symbolic
    fields carry closure, saturation and telescope invariants; only original
    checked container sources need typing. The opaque instantiation helper
    keeps recursive proof checking small. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICCaseInstantiation PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionSimulations TemplateConversionEnvironmentModel
 TemplateNestedPositivity TemplateNestedPositivityRawSoundness TemplateNestedPositivityFieldReadback
 TemplateNestedPositivityOpeningReflection TemplateNestedPositivityReductionReflection
 TemplateNestedPositivityAbstractionReflection TemplateNestedPositivityInstantiation TemplateNestedPositivityDeclared TemplateNestedPositivityProperties
 PCUICNestedPositivitySaturation PCUICNestedPositivitySaturationContexts PCUICNestedPositivitySaturationReduction
 PCUICNestedPositivitySaturationAbstraction PCUICNestedPositivityConstructorShape PCUICNestedPositivitySymbolicSignature
 PCUICNestedPositivitySourceTyping PCUICNestedPositivitySelectedMarker PCUICPositivitySkeleton.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Interpretation.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:forall universes,∥ Property1(Σ.1,universes) ∥)
 (hHeads:forall universes,∥ DeclarativeNeutralInjectivity(Σ.1,universes) ∥)
 (hNorm:forall universes,∥ PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(Σ.1,universes) ∥)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername) (md:mutual_inductive_body).
Let instance:=abstract_ind_instance md.
Let arities:=map ind_realargs md.(ind_bodies).
Lemma nested_instantiated_field_reflect signature name container body cd rawmd marker nrec raw_abstracted u actual (Γ:context) T
 (models:nested_signature_models Σ signature)
 (block:trans_minductive_body name container=Some rawmd)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (owner_count:signature(mkInd name 0) None=Some(ind_realargs body))
 (marker_missing:signature(mkInd marker 0) None=None)
 (length_actual:#|firstn container.(ind_npars) actual|=#|smash_context [] container.(ind_params)|)
 (actual_saturated:forallb(nested_head_saturated signature) actual)
 (closed_arguments:forallb(closedn #|Γ|) actual)
 (typed:typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
   (nested_constructor_source name container body cd) T)
 (original:TemplateNestedPositivityAbstraction.nested_raw_abstraction declarations
   (mkInd name 0) (mkInd marker 0) (abstract_ind_instance container) nrec
   (firstn nrec (map Ast.tRel (List.rev(seq 0 rawmd.(Ast.Env.ind_npars)))))
   (nested_template_source (mkInd name 0) rawmd
     (trans_constructor_body name 1 #|container.(ind_params)| (abstract_ind_instance container) cd)) raw_abstracted) :
 ∥ ∑ abstracted,
   abstract_nested_constructor Σ (mkInd name 0) (mkInd marker 0) (abstract_ind_instance container) nrec
     (firstn nrec (to_extended_list(smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
   (trans(nested_constructor_instance u (firstn container.(ind_npars) actual) abstracted)=
     Ast.subst0 (List.rev(firstn rawmd.(Ast.Env.ind_npars) (map trans actual))) (subst_instance u raw_abstracted)) *
   closedn #|Γ| (nested_constructor_instance u (firstn container.(ind_npars) actual) abstracted) *
   nested_head_saturated (nested_signature_add signature (mkInd marker 0) (ind_realargs body-nrec))
     (nested_constructor_instance u (firstn container.(ind_npars) actual) abstracted) *
   nested_constructor_telescope (mkInd marker 0)
     (nested_constructor_instance u (firstn container.(ind_npars) actual) abstracted) ∥.
Proof.
 pose proof(template_completed_environment_view wfΣ declarations translated) as view.
 pose proof(nested_template_environment_view_universes Σ container.(ind_universes) declarations view) as source_view.
 destruct(hInj container.(ind_universes)) as [container_injectivity].
 destruct(hHeads container.(ind_universes)) as [container_heads].
 destruct(hNorm container.(ind_universes)) as [container_normalization].
 destruct(nested_original_abstraction_raw_reflect (Σ:=(Σ.1,container.(ind_universes)))
   wfΣ container_injectivity container_heads container_normalization declarations source_view
   name container body cd rawmd (mkInd marker 0) nrec raw_abstracted T block (eq_sym parameters) typed original)
   as [[abstracted [abstraction output]]].
 pose(target_signature:=nested_signature_add signature (mkInd marker 0) (ind_realargs body-nrec)).
 assert(source_models:nested_signature_models (Σ.1,container.(ind_universes)) signature) by exact models.
 destruct(nested_translated_block_data _ _ _ block) as [_ [_ npars]].
         assert(abstraction_here:abstract_nested_constructor Σ (mkInd name 0) (mkInd marker 0)
           (abstract_ind_instance container) nrec
           (firstn nrec (to_extended_list(smash_context [] container.(ind_params))))
           (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted).
         { eapply abstract_nested_constructor_red_impl; [|exact abstraction].
           intros Δ a b reduces. destruct Σ as [global universes]. exact(nested_positivity_reduction_universes global container.(ind_universes) universes Δ a b reduces). }
         assert(source_sat:nested_head_saturated signature (nested_constructor_source name container body cd)).
         { exact(env_prop_typing typing_head_saturation (Σ.1,container.(ind_universes)) wfΣ _ _ _ typed signature source_models). }
         assert(field_sat:nested_head_saturated target_signature
           (nested_constructor_instance u (firstn container.(ind_npars) actual) abstracted)).
         { eapply nested_abstraction_instance_saturated; [exact wfΣ|exact models|exact owner_count|exact marker_missing|exact abstraction_here|exact source_sat|].
           apply All_forallb, All_firstn; now apply forallb_All. }
         assert(field_closed:closedn #|Γ| (nested_constructor_instance u (firstn container.(ind_npars) actual) abstracted)).
         { eapply nested_constructor_instance_closed; [exact abstraction_here| |apply All_forallb, All_firstn; now apply forallb_All].
           rw length_actual. exact(subject_closed (Σ:=(Σ.1,container.(ind_universes))) (wfΣ:=wfΣ) typed). }
         assert(field_shape:nested_constructor_telescope (mkInd marker 0)
           (nested_constructor_instance u (firstn container.(ind_npars) actual) abstracted)).
         { apply nested_constructor_instance_telescope. eapply nested_constructor_abstraction_telescope; [exact abstraction_here|].
           apply nested_constructor_source_telescope. }
         assert(field_erased:trans(nested_constructor_instance u (firstn container.(ind_npars) actual) abstracted)=
           Ast.subst0 (List.rev(firstn rawmd.(Ast.Env.ind_npars) (map trans actual))) (subst_instance u raw_abstracted)).
         { rw nested_constructor_instance_trans output -firstn_map npars. reflexivity. }
 apply sq. exists abstracted. repeat split; assumption.
Qed.
Fixpoint nested_raw_argument_reflect heads depth raw
 (checked:nested_raw_argument declarations kn instance arities heads depth raw) {struct checked} :
 forall (Γ:context) t signature, #|Γ|=depth -> trans t=raw -> closedn #|Γ| t ->
 nested_head_saturated signature t -> nested_symbolic_signature Σ kn md heads signature ->
 All(fun h:nesting_head=>h.1.(inductive_mind)<>kn) heads ->
 ∥ nested_positive_argument Σ kn md heads Γ t ∥
with nested_raw_container_reflect heads depth head u reduce raw
 (checked:nested_raw_constructor declarations kn instance arities heads depth head u reduce raw) {struct checked} :
 forall (Γ:context) t signature, #|Γ|=depth -> trans t=raw -> closedn #|Γ| t ->
 nested_head_saturated signature t -> nested_symbolic_signature Σ kn md heads signature ->
 All(fun h:nesting_head=>h.1.(inductive_mind)<>kn) heads ->
 nested_constructor_telescope head t -> ∥ nested_positive_container Σ kn md heads Γ head u t ∥.
Proof.
 - destruct checked as
   [heads depth raw absent|heads depth na A B absent body|heads depth na b A B body|
    heads depth raw ind u args shape member absent|heads depth raw args ind u shape accepted absent|
    heads depth raw next step rest|heads depth raw ind u args rawmd rawbody marker nrec shape lookup opening fresh prefix fields];
   intros Γ t signature length erased closed saturated valid active; subst depth.
   + apply sq,npa_closed. apply nested_field_absent; [exact closed|].
     unfold nested_template_absent in absent. apply andb_and in absent as [_ absent]. now rw erased.
   + destruct(template_trans_product_inv _ _ _ _ erased) as [sa [sb [domain [codomain [[same domain_erased] body_erased]]]]].
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     rw same in closed_core saturated_core. clear closed saturated.
     rename closed_core into closed, saturated_core into saturated.
     cut(∥ nested_positive_argument Σ kn md heads Γ (source_surface_core t) ∥);
       [intros [core]; exact(sq(nested_positive_argument_core _ _ _ _ _ core))|rw same].
     cbn[closedn] in closed. apply andb_and in closed as [domain_closed body_closed].
     cbn[nested_head_saturated] in saturated. apply andb_and in saturated as [domain_sat body_sat].
     destruct(nested_raw_argument_reflect _ _ _ body (Γ,,vass na sa domain) codomain signature eq_refl body_erased body_closed body_sat valid active) as [positive].
     apply sq. eapply npa_product; [|exact positive]. apply nested_field_absent; [exact domain_closed|].
     unfold nested_template_absent in absent. apply andb_and in absent as [_ absent]. now rw domain_erased.
   + destruct(nested_trans_let_inv _ _ _ _ _ (source_surface_core_not_lift t) (eq_trans (template_trans_source_surface_core t) erased)) as [sa [value [domain [bodyterm [cache [[[same value_erased] domain_erased] body_erased]]]]]].
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     rw same in closed_core saturated_core. clear closed saturated.
     rename closed_core into closed, saturated_core into saturated.
     cut(∥ nested_positive_argument Σ kn md heads Γ (source_surface_core t) ∥);
       [intros [core]; exact(sq(nested_positive_argument_core _ _ _ _ _ core))|rw same].
     destruct(nested_field_substitution_valid _ _ _ _ _ _ _ _ closed saturated) as [next_closed next_sat].
     assert(next_erased:trans(subst10 value bodyterm)=Ast.subst0 [b] B).
     { rw trans_subst body_erased. cbn. now rw value_erased. }
     destruct(nested_raw_argument_reflect _ _ _ body Γ _ signature eq_refl next_erased next_closed next_sat valid active) as [positive].
     apply sq. now apply npa_let.
   + destruct(All_In _ _ _ member active) as [different]. apply sq,npa_closed.
     eapply nested_active_head_closed; [exact closed|now rw erased|exact different|exact absent].
   + rw -erased in shape,accepted.
     destruct(nested_recursive_field_readback _ _ _ _ _ _ _ _ _ valid saturated shape accepted)
       as [body [actual [[[selected univ] same] arguments]]]. subst u.
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     rw same in closed_core saturated_core. clear closed saturated.
     rename closed_core into closed, saturated_core into saturated.
     cut(∥ nested_positive_argument Σ kn md heads Γ (source_surface_core t) ∥);
       [intros [core]; exact(sq(nested_positive_argument_core _ _ _ _ _ core))|rw same].
     cbn[closedn] in closed. apply sq. eapply npa_recursive with(body:=body); [| |exact selected].
     * cbn[nested_head_saturated] in saturated. apply andb_and in saturated as [count _].
       assert(found:signature ind None=Some(ind_realargs body)).
       { destruct selected as [owner chosen]. destruct ind as [ownerName idx]; cbn in owner,chosen |- *.
         subst ownerName. exact(nested_symbolic_current valid idx body chosen). }
       unfold nested_head_count in count. rw found in count. now apply Nat.eqb_eq in count.
     * apply nested_field_arguments_absent; [exact closed|now rw arguments].
   + rw -erased in step.
     destruct(nested_positivity_reduct_reflect wfΣ translated signature (nested_symbolic_models valid) t Γ next saturated step)
       as [[result [reduces result_erased]]].
     apply pos_at_reduction in reduces.
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     assert(result_closed:closedn #|Γ| result).
     { clear -reduces closed_core. induction reduces; [exact closed_core|].
       apply IHreduces. eapply positivity_step_closed; eassumption. }
     assert(result_sat:nested_head_saturated signature result)
       by exact(nested_head_saturated_reduction wfΣ signature (nested_symbolic_models valid) _ _ _ reduces saturated_core).
     destruct(nested_raw_argument_reflect _ _ _ rest Γ result signature eq_refl result_erased result_closed result_sat valid active) as [positive].
     apply sq. apply nested_positive_argument_core. eapply npa_reduction; [exact reduces|exact positive].
   + rw -erased in shape.
     destruct(nested_foreign_field_readback wfΣ translated signature (nested_symbolic_models valid)
       kn #|Γ| t ind u args rawmd rawbody saturated shape lookup opening)
       as [container [body [actual [[[[declared block] body_translated] same] arguments]]]].
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     rw same in closed_core saturated_core. clear closed saturated.
     rename closed_core into closed, saturated_core into saturated.
     cut(∥ nested_positive_argument Σ kn md heads Γ (source_surface_core t) ∥);
       [intros [core]; exact(sq(nested_positive_argument_core _ _ _ _ _ core))|rw same].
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
       abstract_nested_constructor Σ (mkInd name 0) (mkInd marker 0) (abstract_ind_instance container) nrec
         (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
         (smash_context [] container.(ind_params)) (nested_constructor_source name container body cd) abstracted *
       nested_positive_container Σ kn md ((mkInd marker 0,u)::heads) Γ (mkInd marker 0) u
         (nested_constructor_instance u (firstn container.(ind_npars) actual) abstracted)) body.(ind_ctors) ∥).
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
         pose proof abstracts as original. unfold nested_reduction_abstraction in original.
         rw source_equal abstract_instance in original.
         destruct(nested_instantiated_field_reflect signature name container body cd rawmd marker nrec raw_abstracted u actual (Γ:context) T
           (nested_symbolic_models valid) block parameters owner_count marker_missing length_actual actual_saturated closed_arguments typed original)
           as [[abstracted [[[[abstraction_here field_erased] field_closed] field_sat] field_shape]]].
         rw arguments in field_erased.
         destruct(nested_raw_container_reflect _ _ _ _ _ _ child Γ _ target_signature eq_refl field_erased field_closed field_sat extended target_active field_shape) as [positive].
         destruct(traverse sources remaining constructors tail_equal typed_tail) as [tail].
         apply sq. constructor; [exists abstracted;split;assumption|exact tail]. }
     destruct interpreted as [interpreted]. apply sq.
     eapply nested_positive_argument_one_marker with (container:=container) (body:=body) (nrec:=nrec) (selected:=marker);
       try eassumption; try reflexivity.
     * eapply All_impl; [exact head_fresh|]. intros h evidence. exact (box evidence).
     * eapply All_impl; [exact argument_fresh|]. intros a evidence. exact (box evidence).
 - destruct checked as
   [heads depth head u reduce raw args erased_head absent|
    heads depth head u reduce na A B domain body|
    heads depth head u reduce na b A B body|
    heads depth head u raw next step rest];
   intros Γ t signature length erased closed saturated valid active telescope; subst depth.
   + rw -erased in erased_head.
     destruct(nested_telescope_conclusion_readback _ _ _ _ _ telescope erased_head) as [actual [same arguments]]. subst t.
     apply sq,npc_conclusion. apply nested_field_arguments_absent; [exact closed|now rw arguments].
   + assert(plain:source_surface_core t=t) by (destruct telescope; reflexivity).
     destruct(template_trans_product_inv _ _ _ _ erased) as [sa [sb [A' [B' [[same domain_erased] body_erased]]]]]. rw plain in same. subst t.
     cbn[closedn] in closed. apply andb_and in closed as [domain_closed body_closed].
     cbn[nested_head_saturated] in saturated. apply andb_and in saturated as [domain_sat body_sat].
     assert(body_shape:nested_constructor_telescope head B') by now inversion telescope.
     destruct(nested_raw_argument_reflect _ _ _ domain Γ A' signature eq_refl domain_erased domain_closed domain_sat valid active) as [domain_positive].
     destruct(nested_raw_container_reflect _ _ _ _ _ _ body (Γ,,vass na sa A') B' signature eq_refl body_erased body_closed body_sat valid active body_shape) as [body_positive].
     apply sq. now apply npc_product.
   + destruct(nested_trans_let_inv t _ _ _ _ ltac:(destruct telescope; exact I) erased) as [sa [value [A' [B' [cache [[[same value_erased] domain_erased] body_erased]]]]]]. subst t.
     destruct(nested_field_substitution_valid _ _ _ _ _ _ _ _ closed saturated) as [next_closed next_sat].
     assert(next_erased:trans(subst10 value B')=Ast.subst0 [b] B).
     { rw trans_subst body_erased. cbn. now rw value_erased. }
     assert(next_shape:nested_constructor_telescope head(subst10 value B')).
     { apply nested_constructor_telescope_subst. now inversion telescope. }
     destruct(nested_raw_container_reflect _ _ _ _ _ _ body Γ _ signature eq_refl next_erased next_closed next_sat valid active next_shape) as [positive].
     apply sq. now apply npc_let.
   + rw -erased in step.
     destruct(nested_positivity_reduct_reflect wfΣ translated signature (nested_symbolic_models valid) t Γ next saturated step)
       as [[result [reduces result_erased]]].
     apply pos_at_reduction in reduces.
     pose proof(nested_surface_core_closed _ _ closed) as closed_core.
     pose proof(nested_surface_core_saturated _ _ saturated) as saturated_core.
     assert(result_closed:closedn #|Γ| result).
     { clear -reduces closed_core. induction reduces; [exact closed_core|].
       apply IHreduces. eapply positivity_step_closed; eassumption. }
     assert(result_sat:nested_head_saturated signature result)
       by exact(nested_head_saturated_reduction wfΣ signature (nested_symbolic_models valid) _ _ _ reduces saturated_core).
     assert(plain:source_surface_core t=t) by (destruct telescope; reflexivity). rw plain in reduces.
     assert(result_shape:nested_constructor_telescope head result) by (eapply nested_constructor_telescope_reduction; eassumption).
     destruct(nested_raw_container_reflect _ _ _ _ _ _ rest Γ result signature eq_refl result_erased result_closed result_sat valid active result_shape) as [positive].
     apply sq. eapply npc_reduction; [exact reduces|exact positive].
Defined.
Lemma nested_raw_constructor_reflect i heads depth head u reduce raw
 (checked:nested_raw_constructor declarations kn instance arities heads depth head u reduce raw) :
 heads=[] -> head=mkInd kn i -> u=instance -> reduce=false ->
 forall (Γ:context) t signature, #|Γ|=depth -> trans t=raw -> closedn #|Γ| t ->
 nested_head_saturated signature t -> nested_symbolic_signature Σ kn md [] signature ->
 nested_constructor_telescope (mkInd kn i) t -> ∥ nested_positive_constructor Σ kn md i Γ t ∥.
Proof.
 revert heads depth head u reduce raw checked. fix outer 7.
 intros heads depth head u reduce raw checked.
 destruct checked as
   [heads depth head u reduce raw args erased_head absent|
    heads depth head u reduce na A B domain body|
    heads depth head u reduce na b A B body|
    heads depth head u raw next step rest];
   intros heads_equal head_equal instance_equal reduce_equal;
   try discriminate; subst heads head u reduce;
   intros Γ t signature length erased closed saturated valid telescope; subst depth.
 - rw -erased in erased_head.
   destruct(nested_telescope_conclusion_readback _ _ _ _ _ telescope erased_head) as [actual [same arguments]]. subst t.
   apply sq,npc_outer_conclusion. apply nested_field_arguments_absent; [exact closed|now rw arguments].
 - assert(plain:source_surface_core t=t) by (destruct telescope; reflexivity).
     destruct(template_trans_product_inv _ _ _ _ erased) as [sa [sb [A' [B' [[same domain_erased] body_erased]]]]]. rw plain in same. subst t.
   cbn[closedn] in closed. apply andb_and in closed as [domain_closed body_closed].
   cbn[nested_head_saturated] in saturated. apply andb_and in saturated as [domain_sat body_sat].
   assert(body_shape:nested_constructor_telescope (mkInd kn i) B') by now inversion telescope.
   destruct(nested_raw_argument_reflect _ _ _ domain Γ A' signature eq_refl domain_erased domain_closed domain_sat valid All_nil) as [domain_positive].
   destruct(outer _ _ _ _ _ _ body eq_refl eq_refl eq_refl eq_refl (Γ,,vass na sa A') B' signature eq_refl body_erased body_closed body_sat valid body_shape) as [body_positive].
   apply sq. now apply npc_outer_product.
 - destruct(nested_trans_let_inv t _ _ _ _ ltac:(destruct telescope; exact I) erased) as [sa [value [A' [B' [cache [[[same value_erased] domain_erased] body_erased]]]]]]. subst t.
   destruct(nested_field_substitution_valid _ _ _ _ _ _ _ _ closed saturated) as [next_closed next_sat].
   assert(next_erased:trans(subst10 value B')=Ast.subst0 [b] B).
   { rw trans_subst body_erased. cbn. now rw value_erased. }
   assert(next_shape:nested_constructor_telescope (mkInd kn i)(subst10 value B')).
   { apply nested_constructor_telescope_subst. now inversion telescope. }
   destruct(outer _ _ _ _ _ _ body eq_refl eq_refl eq_refl eq_refl Γ _ signature eq_refl next_erased next_closed next_sat valid next_shape) as [positive].
   apply sq. now apply npc_outer_let.
Qed.
End Interpretation.
