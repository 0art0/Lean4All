(* Distributed under the terms of the MIT license. *)
(** Reflection of guarded selected reduction for structurally saturated terms.
    Checked declarations and complete prefix readback supply environmental
    obligations; no typing judgment is assumed for symbolic marker heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICCases PCUICPositivityReduction PCUICSize.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionSimulations
 TemplateNestedPositivityReduction TemplateNestedPositivitySaturation PCUICNestedPositivitySaturation
 PCUICPositivityReduce TemplateDirectPositivity TemplateDirectPositivityReduction TemplateDirectPositivityReflection
 TemplateNestedPositivity TemplateNestedPositivityCaseReadback TemplateConversionAgreements TemplateNestedPositivityInstantiation.
From Stdlib Require Import ssreflect ssrbool Lia Wf_nat.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionHeadReduction TemplateConversionCase TemplateConversionSimulation.
Local Open Scope type_scope.
Lemma nested_reduction_guard_app declarations f args :
 direct_positivity_fix_head f=false ->
 (match f with Ast.tLambda _ _ _ | Ast.tApp _ [] => False | _=>True end) ->
 nested_template_reduction_guard declarations (Ast.mkApps f args)=nested_template_reduction_guard declarations f.
Proof.
 intros nonfix shape. destruct args as [|a args]; [now rw AstUtils.mkApps_nil|].
 destruct f; cbn [Ast.mkApps nested_template_reduction_guard] in *; try contradiction; try reflexivity; try discriminate nonfix.
 destruct args0 as [|b rest]; [contradiction|].
 unfold direct_positivity_fix_head,AstUtils.decompose_app in nonfix. cbn [fst] in nonfix.
 destruct f; cbn [Ast.mkApps nested_template_reduction_guard] in *; try reflexivity; discriminate.
Qed.
Lemma nested_reduct_app declarations f args
 (nonfix:direct_positivity_fix_head f=false)
 (shape:match f with Ast.tLambda _ _ _ | Ast.tApp _ [] => False | _=>True end) :
 nested_template_reduct declarations (Ast.mkApps f args)=
 option_map (fun f'=>Ast.mkApps f' args) (nested_template_reduct declarations f).
Proof.
 unfold nested_template_reduct. rw (nested_reduction_guard_app _ _ _ nonfix shape).
 rw (direct_positivity_reduct_app _ _ _ nonfix shape).
 now destruct nested_template_reduction_guard.
Qed.
Lemma nested_reduct_unfold declarations t result :
 nested_template_reduct declarations t=Some result ->
 (nested_template_reduction_guard declarations t=true) *
 (direct_positivity_reduct declarations t=Some result).
Proof.
 unfold nested_template_reduct. destruct nested_template_reduction_guard; intro result_eq;
 [now split|discriminate].
Qed.
Lemma nested_raw_subst_context_length values k ctx :
 #|template_subst_context values k ctx|= #|ctx|.
Proof. induction ctx; cbn; congruence. Qed.
Lemma nested_raw_names_length names ctx result :
 template_context_names names ctx=Some result -> #|names|= #|ctx|.
Proof.
 induction names in ctx,result|-*; destruct ctx; cbn; intro ready; try discriminate; try reflexivity.
 destruct(template_context_names names ctx) as [rest|] eqn:found; [|discriminate].
 f_equal. eapply IHnames; eassumption.
Qed.
Lemma nested_fields_names_length ind u md cd params names fields :
 template_fields_context ind u md cd params names=Some fields -> #|names|= #|cd.(Ast.Env.cstr_args)|.
Proof.
 unfold template_fields_context. destruct(template_parameter_values md u params) as [values|]; [|discriminate].
 intro ready. apply nested_raw_names_length in ready.
 now rw !nested_raw_subst_context_length /TemplateBasicAst.map_context length_map in ready.
Qed.
Section Lookup.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ:global_env_ext}
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Lemma nested_lookup_reflect name raw :
 template_lookup declarations name=Some raw ->
 ∑ decl, (lookup_env Σ name=Some decl) * (trans_global_decl name decl=Some raw).
Proof.
 rw (template_lookup_translated _ _ _ translated).
 destruct (lookup_global Σ.1.(PCUICEnvironment.declarations) name) as [decl|] eqn:found;
 [intro erased; exists decl; now split|discriminate].
Qed.
Lemma nested_inductive_lookup_reflect ind rawmd rawbody :
 template_inductive declarations ind=Some(rawmd,rawbody) ->
 ∑ md body, declared_inductive Σ ind md body *
 (trans_minductive_body ind.(inductive_mind) md=Some rawmd) *
 (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
  (abstract_ind_instance md) body=Some rawbody).
Proof.
 unfold template_inductive.
 destruct(template_lookup declarations ind.(inductive_mind)) as [[cb|rmd]|] eqn:found; try discriminate.
 destruct(nested_lookup_reflect _ _ found) as [[cb|md] [lookup erased]]; [discriminate|].
 cbn [trans_global_decl] in erased.
 destruct(trans_minductive_body ind.(inductive_mind) md) as [r|] eqn:block; [|discriminate].
 injection erased as <-. cbn [option_map].
 destruct(nth_error r.(Ast.Env.ind_bodies) ind.(inductive_ind)) as [one|] eqn:selected; [|discriminate].
 intro same; injection same as <- <-.
 pose proof block as components. unfold trans_minductive_body in components.
 destruct(map_option_out _) as [bodies|] eqn:out; [|discriminate].
 injection components as <-. cbn in selected.
 assert (pairs:All2 (fun x y=>trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)|
   #|md.(ind_params)| (abstract_ind_instance md) x=Some y) md.(ind_bodies) bodies).
 { apply (All2_map_left_inv (P:=fun x y=>x=Some y)). now apply map_option_Some. }
 destruct(All2_nth_error_Some_r ind.(inductive_ind) _ pairs selected) as [body [position erased_body]].
 exists md,body; split; [split; [|exact block]|exact erased_body].
 apply declared_inductive_from_gen. now split.
Qed.
Lemma nested_constructor_lookup_reflect ind k rmd rcd :
 template_constructor declarations ind k=Some(rmd,rcd) ->
 ∑ md body cd, declared_constructor Σ (ind,k) md body cd *
 (trans_minductive_body ind.(inductive_mind) md=Some rmd) *
 (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md) cd=rcd).
Proof.
 unfold template_constructor. destruct(template_inductive declarations ind) as [[raw one]|] eqn:found; [|discriminate].
 destruct(nested_inductive_lookup_reflect _ _ _ found) as [md [body [[declared block] erased]]].
 rw (template_translated_inductive_constructors _ _ _ _ _ _ erased) nth_error_map.
 destruct(nth_error body.(ind_ctors) k) as [cd|] eqn:selected; [|discriminate].
 cbn [option_map]. intro same; injection same as <- <-.
 exists md,body,cd. split; [split; [now split|exact block]|reflexivity].
Qed.
End Lookup.

Lemma nested_constructor_assumptions kn ninds npars u cd :
 template_assumptions (trans_constructor_body kn ninds npars u cd).(Ast.Env.cstr_args)=
 context_assumptions cd.(cstr_args).
Proof.
 change (template_assumptions (abstract_block_context kn ninds npars u (trans_local cd.(cstr_args)))=context_assumptions cd.(cstr_args)).
 unfold abstract_block_context,mapi.
 now rw TemplateConversionRecordTelescope.template_assumptions_map_terms trans_context_assumptions.
Qed.
Section StructuralReflection.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ:global_env_ext} (wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (signature:nested_head_signature) (models:nested_signature_models Σ signature).
Lemma nested_checked_constructor_signature ind k md body cd
 (declared:declared_constructor Σ (ind,k) md body cd) :
 signature ind (Some k)=Some(md.(ind_npars)+context_assumptions cd.(cstr_args))%nat.
Proof.
 pose proof(models.2 ind k md body cd Instance.empty declared) as count.
 unfold cstr_telescope,app_context in count.
 rw context_assumptions_rev context_assumptions_app !context_assumptions_subst_instance in count.
 rw (declared_minductive_ind_npars (wfΣ:=wfΣ) (proj1 (proj1 declared))) Nat.add_comm.
 exact count.
Qed.
Lemma nested_guarded_constructor_readback t ind k u args
 (saturated:nested_head_saturated signature t)
 (decomposed:AstUtils.decompose_app(trans t)=(Ast.tConstruct ind k u,args))
 (count:nested_template_constructor_count declarations ind k args) :
 ∑ source, (t=tConstruct ind k u source) * (map trans source=args).
Proof.
 unfold nested_template_constructor_count in count.
 destruct(template_constructor declarations ind k) as [[rawmd rawcd]|] eqn:found; [|discriminate].
 destruct(nested_constructor_lookup_reflect translated _ _ _ _ found)
  as [md [body [cd [[declared block] <-]]]].
 destruct(nested_translated_block_data _ _ _ block) as [_ [_ npars]].
 rw npars nested_constructor_assumptions in count. apply Nat.eqb_eq in count.
 eapply nested_saturated_constructor_readback; [exact saturated| |exact count|exact decomposed].
 exact(nested_checked_constructor_signature _ _ _ _ _ declared).
Qed.
Lemma nested_case_constructor_reflect Γ ci p k u args brs raw
 (reduces:nested_template_reduct declarations (trans(tCase ci p (tConstruct ci.(ci_ind) k u args) brs))=Some raw) :
 ∥ ∑ result, positivity_step Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) result * (trans result=raw) ∥.
Proof.
 destruct(nested_reduct_unfold _ _ _ reduces) as [guard selected].
 cbn [trans nested_template_reduction_guard] in guard.
 rw AstUtils.decompose_app_mkApps in guard; [reflexivity|]. cbn in guard.
 destruct(template_inductive declarations ci.(ci_ind)) as [[rawmd rawbody]|] eqn:lookup; [|discriminate].
 destruct(nested_inductive_lookup_reflect translated _ _ _ lookup) as [md [body [[declared block] erased_body]]].
 destruct(nested_translated_block_data _ _ _ block) as [params [instance npars]].
 apply andb_and in guard as [front constructor_count]. apply andb_and in front as [front parameter_count].
 apply andb_and in front as [parameter_number universe].
 apply Nat.eqb_eq in parameter_number. apply Nat.eqb_eq in parameter_count.
 change (is_true(eqb (subst_instance p.(puinst) (nested_template_instance rawmd)) p.(puinst))) in universe.
 apply eqb_eq in universe. rw instance in universe.
 rw length_map npars in parameter_count. rw npars in parameter_number.
 unfold nested_template_constructor_count,template_constructor in constructor_count. rw lookup in constructor_count.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ erased_body) nth_error_map in constructor_count.
 destruct(nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|discriminate].
 cbn [option_map] in constructor_count. rw length_map npars nested_constructor_assumptions in constructor_count.
 apply Nat.eqb_eq in constructor_count.
 cbn [trans direct_positivity_reduct] in selected. rw lookup in selected.
 rw (template_translated_relevance _ _ _ _ _ _ erased_body) in selected.
 destruct body.(ind_relevance) eqn:relevant; [|discriminate].
 rw AstUtils.decompose_app_mkApps in selected; [reflexivity|]. cbn in selected. rw eqb_refl in selected.
 pose proof selected as computed.
 unfold direct_positivity_iota in computed.
 rw lookup /= (template_translated_inductive_constructors _ _ _ _ _ _ erased_body) nth_error_map found /= nth_error_map in computed.
 destruct(nth_error brs k) as [br|] eqn:branch; [|discriminate]. cbn [option_map] in computed.
 destruct(template_fields_context _ _ _ _ _ _) as [fields|] eqn:field_context; [|discriminate].
 pose proof(nested_fields_names_length _ _ _ _ _ _ _ field_context) as names.
 cbn [template_erased_branch] in names. rw length_map in names.
 change (#|br.(bcontext)|= #|abstract_block_context ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) (trans_local cd.(cstr_args))|) in names.
 unfold abstract_block_context in names. rw mapi_length trans_local_length in names.
 assert (arity:#|args|=(ci.(ci_npar)+context_assumptions cd.(cstr_args))%nat) by now rw parameter_number.
 assert (parameters:#|p.(pparams)|=context_assumptions md.(ind_params)).
 { rw parameter_count. exact(declared_minductive_ind_npars (wfΣ:=wfΣ) (proj1 declared)). }
 pose proof(nested_declared_iota_trans declarations ci p args brs md body cd br k rawmd rawbody
  block erased_body lookup found branch universe parameters arity names) as simulated.
 rw selected in simulated. injection simulated as same.
 apply sq. eexists; split; [|symmetry; exact same].
 eapply pos_iota; [exact(declared_inductive_lookup_gen(declared_inductive_to_gen (wfΣ:=wfΣ) declared))
 |exact relevant|exact found|exact branch|exact arity|exact parameter_count|
 exact(closed_cstr_branch_context_npars (wfΣ:=wfΣ) (conj declared found))|exact names].
Qed.
Lemma nested_case_reflect Γ ci p c brs raw
 (saturated:nested_head_saturated signature c)
 (recursive:forall rawc, nested_template_reduct declarations (trans c)=Some rawc ->
    ∥ ∑ result, positivity_step Σ Γ c result * (trans result=rawc) ∥)
 (reduces:nested_template_reduct declarations (trans(tCase ci p c brs))=Some raw) :
 ∥ ∑ result, positivity_step Σ Γ (tCase ci p c brs) result * (trans result=raw) ∥.
Proof.
 destruct(nested_reduct_unfold _ _ _ reduces) as [guard selected].
 cbn [trans direct_positivity_reduct] in selected.
 destruct(template_inductive declarations ci.(ci_ind)) as [[rawmd rawbody]|] eqn:lookup; [|discriminate].
 destruct rawbody.(Ast.Env.ind_relevance) eqn:relevant; [|discriminate].
 destruct(AstUtils.decompose_app (trans c)) as [head args] eqn:shape.
 assert (fallback: nested_template_reduction_guard declarations (trans c) ->
  option_map (fun t => Ast.tCase ci (template_erased_predicate p) t (map template_erased_branch brs))
   (direct_positivity_reduct declarations (trans c))=Some raw ->
  ∥ ∑ result, positivity_step Σ Γ (tCase ci p c brs) result * (trans result=raw) ∥).
 { intros accepted ready. destruct(direct_positivity_reduct declarations (trans c)) as [next|] eqn:step; [|discriminate].
   assert(run:nested_template_reduct declarations (trans c)=Some next) by now unfold nested_template_reduct; rw accepted.
   destruct(recursive _ run) as [[result [stepped erased]]]. injection ready as <-.
   apply sq. exists(tCase ci p result brs). split.
   - destruct(nested_inductive_lookup_reflect translated _ _ _ lookup) as [md [body [[declared block] erased_body]]].
     eapply pos_step_case; [exact(declared_inductive_lookup_gen(declared_inductive_to_gen (wfΣ:=wfΣ) declared))| |exact stepped].
     now rw (template_translated_relevance _ _ _ _ _ _ erased_body) in relevant.
   - cbn[trans]; now rw erased. }
 cbn [trans nested_template_reduction_guard] in guard. rw shape in guard.
 destruct head; try solve [eapply fallback; eassumption].
 destruct(eqb_spec ind ci.(ci_ind)); [subst ind|discriminate].
 cbn in guard. rw lookup in guard. apply andb_and in guard as [_ full].
 destruct(nested_guarded_constructor_readback _ _ _ _ _ saturated shape full)
  as [source [-> erased]]. now apply nested_case_constructor_reflect.
Qed.
Lemma nested_projection_reflect Γ pr u params sort c raw
 (saturated:nested_head_saturated signature c)
 (recurse:forall answer, nested_template_reduct declarations (trans c)=Some answer ->
   ∥ ∑ result, positivity_step Σ Γ c result * (trans result=answer) ∥)
 (reduces:nested_template_reduct declarations (trans(tProj pr u params sort c))=Some raw) :
 ∥ ∑ result, positivity_step Σ Γ (tProj pr u params sort c) result * (trans result=raw) ∥.
Proof.
 destruct(nested_reduct_unfold _ _ _ reduces) as [guard selected].
 cbn [trans nested_template_reduction_guard] in guard.
 cbn [trans direct_positivity_reduct] in selected.
 destruct(AstUtils.decompose_app(trans c)) as [head args] eqn:spine. destruct head.
 all: try (destruct(direct_positivity_reduct declarations (trans c)) as [next|] eqn:step; [|discriminate];
   assert (substep:nested_template_reduct declarations (trans c)=Some next) by
    (unfold nested_template_reduct; now rw guard step);
   destruct(recurse _ substep) as [[result [source_step erased]]];
   apply sq; exists(tProj pr u params sort result); split;
   [now apply pos_step_proj|injection selected as <-; cbn [trans]; now rw erased]).
 - destruct(eqb_spec ind pr.(proj_ind)); [subst ind|discriminate].
   destruct idx; [|discriminate].
   destruct(nested_guarded_constructor_readback _ _ _ _ _ saturated spine guard)
     as [source [shape erased]]. subst c.
   cbn in selected. rw -erased nth_error_map in selected.
   destruct(nth_error source (pr.(proj_npars)+pr.(proj_arg))) as [argument|] eqn:found; [|discriminate].
   injection selected as <-. apply sq; exists argument; split; [now apply pos_proj|reflexivity].
 - destruct(template_trans_cofix_spine_inv _ _ _ _ spine)
     as [source [arguments [[shape definitions] erased]]]. subst c.
   rw -definitions trans_unfold_cofix in selected.
   destruct(unfold_cofix source idx) as [[narg body]|] eqn:unfolding; [|discriminate].
   injection selected as <-. apply sq; exists(tProj pr u params sort (mkApps body arguments)); split.
   + now apply pos_cofix_proj with (narg:=narg).
   + cbn [trans]. now rw trans_mkApps erased.
Qed.
Lemma nested_fix_reflect Γ ds idx args raw
 (saturated:forallb (fun a=>nested_head_saturated signature a.(aa_arg)) args)
 (recurse:forall n a rawarg, nth_error args n=Some a ->
   nested_template_reduct declarations (trans a.(aa_arg))=Some rawarg ->
   ∥ ∑ result, positivity_step Σ Γ a.(aa_arg) result * (trans result=rawarg) ∥)
 (reduces:nested_template_reduct declarations (trans(mkApps (tFix ds idx) args))=Some raw) :
 ∥ ∑ result, positivity_step Σ Γ (mkApps(tFix ds idx) args) result * (trans result=raw) ∥.
Proof.
 destruct(nested_reduct_unfold _ _ _ reduces) as [guard selected].
 rw trans_mkApps direct_positivity_reduct_fix /direct_positivity_fix trans_fix_relevance trans_unfold_fix in selected.
 fold(fix_recursive_relevance ds idx) in selected.
 destruct(fix_recursive_relevance ds idx) as [[|]|] eqn:relevance;
 destruct(unfold_fix ds idx) as [[narg body]|] eqn:unfolding; cbn [option_map fst snd] in selected; try discriminate.
 rw nth_error_map in selected.
 destruct(nth_error args narg) as [a|] eqn:chosen; cbn [option_map fst snd] in selected; try discriminate.
 rw trans_mkApps in guard.
 assert (nonempty:args<>[]) by (intro empty; subst args; destruct narg; discriminate).
 assert (guarded:
   match AstUtils.decompose_app (trans a.(aa_arg)) with
   | (Ast.tConstruct ind k _,arguments)=>nested_template_constructor_count declarations ind k arguments
   | _ => nested_template_reduction_guard declarations (trans a.(aa_arg)) end).
 { destruct args as [|a0 args]; [contradiction|].
   change (nested_template_reduction_guard declarations
     (Ast.tApp (Ast.tFix (map template_erased_definition ds) idx)
       (map (fun a=>trans a.(aa_arg)) (a0::args)))=true) in guard.
   cbn [nested_template_reduction_guard] in guard.
   rw trans_fix_relevance trans_unfold_fix in guard. fold(fix_recursive_relevance ds idx) in guard.
   assert(chosen_raw:nth_error (map (fun a=>trans a.(aa_arg)) (a0::args)) narg=Some(trans a.(aa_arg))) by now rw nth_error_map chosen.
   rw relevance unfolding in guard. cbn [option_map fst snd] in guard. rw chosen_raw in guard. cbn [option_map fst snd] in guard.
   destruct(AstUtils.decompose_app (trans a.(aa_arg))) as [head arguments]. destruct head; try exact guard.
   all: rw direct_positivity_select_nth chosen_raw /= in guard; exact guard. }
 destruct(AstUtils.decompose_app (trans a.(aa_arg))) as [head arguments] eqn:decomposed.
 destruct head; try (cbn [fst] in selected).
 all: lazymatch type of selected with
 | context [direct_positivity_select _ _ _] =>
   rw direct_positivity_select_nth nth_error_map chosen /= in selected;
   destruct(direct_positivity_reduct declarations (trans a.(aa_arg))) as [next|] eqn:step;
   [|discriminate];
   assert(run:nested_template_reduct declarations (trans a.(aa_arg))=Some next) by
     (unfold nested_template_reduct; now rw guarded step);
   destruct(recurse _ _ _ chosen run) as [[result [source_step erased]]];
   destruct(nth_error_split_at args narg a chosen) as [split_args length];
   injection selected as <-; apply sq;
   exists(mkApps(tFix ds idx) (firstn narg args ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) result :: skipn (S narg) args));
   split; [rw {1}split_args; eapply pos_fix_arg; eassumption|
     cbn [trans]; rw trans_mkApps map_app firstn_map /= skipn_map erased; reflexivity]
 | _ => idtac
 end.
 assert(argument:nested_head_saturated signature a.(aa_arg)).
 { pose proof(forallb_nth_error _ _ narg saturated) as valid. now rw chosen in valid. }
 destruct(nested_guarded_constructor_readback _ _ _ _ _ argument decomposed guarded)
   as [source [shape erased]].
 injection selected as <-. apply sq. exists(mkApps body args). split.
 - eapply pos_fix; [exact relevance|exact unfolding|].
   unfold is_constructor. rw nth_error_map chosen /=. change(isConstruct_app a.(aa_arg)=true). now rw shape.
 - now rw trans_mkApps.
Qed.
Theorem nested_positivity_reduct_reflect t : forall Γ raw,
 nested_head_saturated signature t ->
 nested_template_reduct declarations (trans t)=Some raw ->
 ∥ ∑ result, positivity_step Σ Γ t result * (trans result=raw) ∥.
Proof.
 induction t as [t ih] using(well_founded_induction(well_founded_ltof term size)).
 intros Γ raw saturated reduces.
 destruct(fix_spine t) eqn:fixhead.
 - unfold fix_spine in fixhead. destruct(decompose_app t) as [head args] eqn:spine.
   destruct head; try discriminate fixhead.
   pose proof(decompose_app_inv spine) as shape. subst t.
   rw nested_head_saturated_spine in saturated. apply andb_and in saturated as [_ arguments].
   eapply nested_fix_reflect; [exact arguments| |exact reduces].
   intros n a answer chosen step. eapply ih; [| |exact step].
   + unfold ltof. rw size_mkApps. pose proof(nth_error_size (annot_size size) chosen).
     unfold annot_size in *. lia.
   + pose proof(forallb_nth_error _ _ n arguments) as valid. now rw chosen in valid.
 - destruct t as [n|name|e args|s|na sa sb A B|na sa sb A B b|na sb b A body B|
      na sa sb A B f a|kn inst|ind inst args|ind k inst args|ci p c brs|
      pr inst pars s c|ds idx|ds idx|prim].
   all: try (cbn [trans nested_template_reduct nested_template_reduction_guard direct_positivity_reduct] in reduces; discriminate).
   + cbn [trans nested_template_reduct nested_template_reduction_guard direct_positivity_reduct] in reduces.
     injection reduces as <-. apply sq. exists(subst10 b body). split; [apply pos_zeta|now rw trans_subst].
   + rw fix_spine_app in fixhead. cbn [nested_head_saturated] in saturated.
     apply andb_and in saturated as [sf sa0].
     destruct(isLambda f) eqn:lambda.
     * destruct f; try discriminate lambda.
       cbn [trans nested_template_reduct nested_template_reduction_guard direct_positivity_reduct Ast.mkApps] in reduces.
       injection reduces as <-. apply sq. eexists; split; [apply pos_beta|now rw trans_subst].
     * cbn [trans] in reduces.
       rw (nested_reduct_app declarations (trans f) [trans a]
         ltac:(now rw direct_positivity_fix_head_trans) (direct_positive_ordinary_head f lambda)) in reduces.
       destruct(nested_template_reduct declarations (trans f)) as [next|] eqn:step; [|discriminate].
       destruct(ih f ltac:(unfold ltof; cbn; lia) Γ _ sf step) as [[result [source_step erased]]].
       injection reduces as <-. apply sq. exists(tApp na sa sb A B result a). split;
         [now apply pos_step_app|cbn[trans]; now rw erased].
   + cbn [trans nested_template_reduct nested_template_reduction_guard direct_positivity_reduct] in reduces.
     destruct(template_lookup declarations kn) as [[rawcb|rawmd]|] eqn:lookup; try discriminate.
     destruct(nested_lookup_reflect translated _ _ lookup) as [[cb|md] [found translated_decl]];
       [|cbn [trans_global_decl] in translated_decl; destruct(trans_minductive_body kn md); discriminate].
     cbn [trans_global_decl] in translated_decl. injection translated_decl as <-.
     change (option_map (subst_instance inst) (option_map trans cb.(cst_body))=Some raw) in reduces.
     destruct cb.(cst_body) as [body|] eqn:defined; [|discriminate]. injection reduces as <-.
     assert(declared:declared_constant Σ kn cb) by now apply declared_constant_from_gen.
     apply sq. exists(subst_instance inst body). split.
     * eapply pos_delta; [exact found|exact defined|exact(declared_constant_closed_body _ _ _ _ wfΣ declared defined)].
     * now rw trans_subst_instance.
   + destruct args; discriminate reduces.
   + destruct args; discriminate reduces.
   + cbn [nested_head_saturated] in saturated. apply andb_and in saturated as [front _].
     apply andb_and in front as [_ scrutinee]. eapply nested_case_reflect; [exact scrutinee| |exact reduces].
     intros answer step. eapply ih; [unfold ltof; cbn; lia|exact scrutinee|exact step].
   + eapply nested_projection_reflect; [exact saturated| |exact reduces].
     intros answer step. eapply ih; [unfold ltof; cbn; lia|exact saturated|exact step].
   + destruct prim as [tag value]. destruct value; discriminate reduces.
Qed.
End StructuralReflection.
