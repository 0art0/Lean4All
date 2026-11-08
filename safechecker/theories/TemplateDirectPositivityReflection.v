(* Distributed under the terms of the MIT license. *)
(** A successful Template positivity step reflects a source positivity step
    when the input has already been checked. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
  PCUICPositivityReduction PCUICCases PCUICEquality PCUICAnnotatedSpine PCUICAnnotatedProjection
  PCUICSize PCUICWfUniverses PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICBranchInstantiation.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICConstructorObserver
  PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance PCUICNormalCertificate.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectPositivity
  TemplateDirectPositivityReduction PCUICPositivityTypedReduction PCUICPositivityReduce.
From MetaRocq.SafeChecker Require Export TemplateDirectPositivityReduction.
From Stdlib Require Import ssreflect ssrbool Lia Wf_nat.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionEnvironment
  TemplateConversionHeadReduction TemplateConversionCase TemplateConversionSimulation.

Lemma spine_unlifted_head t : spine_unlifted t -> match t with tUp _ _ _ => False | _ => True end.
Proof. destruct t; try (intros; exact I). unfold spine_unlifted. cbn. exact id. Qed.

Lemma direct_positive_ordinary_head t (nonlambda : isLambda t = false)
  (unlifted : match t with tUp _ _ _ => False | _ => True end) :
  match trans t with Ast.tLambda _ _ _ | Ast.tApp _ [] => False | _ => True end.
Proof.
  destruct t; cbn [trans isLambda] in *; try contradiction; try exact I; try discriminate.
  - destruct (trans t3); cbn; try exact I. destruct args; exact I.
  - destruct args; exact I.
  - destruct args; exact I.
  - destruct prim as [tag value]. destruct value; exact I.
Qed.

Section Reflection.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations} (view : template_positivity_view Σ declarations).

Lemma direct_positive_iota_progress Γ ci p k u args brs T md id
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T)
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) :
  ∑ result, positivity_step Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) result.
Proof.
  destruct (constructor_case_branch_data (wfΣ := wfΣ) typed) as [br [branch count]].
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)
    (declared_inductive_to_gen (wfΣ := wfΣ) declared')) as [same_md same_id]. subst md' id'.
  destruct (inversion_tConstruct_decl scrutinee) as [md' [id' [cd [constructor consistent]]]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)
    (declared_inductive_to_gen (wfΣ := wfΣ) (proj1 constructor))) as [same_md same_id]. subst md' id'.
  pose proof (positivity_typed_branch_context wfΣ _ _ _ _ _ _ _ _ _ _ _ typed declared (proj2 constructor) branch) as alpha.
  pose proof (template_case_parameters wfΣ declared side) as parameters.
  pose proof (ctx_inst_length parameters) as parameter_count.
  rw context_assumptions_rev context_assumptions_subst_instance
    -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)) in parameter_count.
  eexists. eapply pos_iota.
  - exact (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) declared)).
  - exact relevant.
  - exact (proj2 constructor).
  - exact branch.
  - rw (eq_context_upto_names_context_assumptions _ _ alpha) cstr_branch_context_assumptions in count. exact count.
  - exact parameter_count.
  - exact (closed_cstr_branch_context_npars (wfΣ := wfΣ) constructor).
  - rw (All2_length alpha). apply cstr_branch_context_length.
Qed.

(** A term typed at an inductive type is not a lift, nor a spine headed by one. *)
Lemma typed_inductive_unlifted {Γ t i u args} :
  typing Σ Γ t (tInd i u args) -> spine_unlifted t.
Proof.
  intros typed. unfold spine_unlifted.
  destruct (decompose_app t) as [h l] eqn:spine. cbn [fst].
  rw (decompose_app_inv spine) in typed.
  destruct h; try exact I.
  destruct l as [|a l].
  - cbn in typed. exfalso. eapply typed_lift_not_inductive; [eassumption..|apply PCUICConversionChain.chain_nil].
  - exact (typed_spine_head_not_lift wfΣ hInj hNorm typed ltac:(discriminate)).
Qed.

Lemma typed_root_unlifted {Γ t T} :
  typing Σ Γ t T -> match t with tUp _ _ _ => False | _ => True end -> spine_unlifted t.
Proof.
  intros typed root. unfold spine_unlifted.
  destruct (decompose_app t) as [h l] eqn:spine. cbn [fst].
  rw (decompose_app_inv spine) in typed root.
  destruct h; try exact I.
  destruct l as [|a l].
  - exact root.
  - exact (typed_spine_head_not_lift wfΣ hInj hNorm typed ltac:(discriminate)).
Qed.

Lemma direct_positive_fix_progress Γ ds idx args T raw
  (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
  (recurse : forall n a raw,
    nth_error args n = Some a -> spine_unlifted a.(aa_arg) ->
    direct_positivity_reduct declarations (trans a.(aa_arg)) = Some raw ->
    ∥ ∑ result, positivity_step Σ Γ a.(aa_arg) result ∥)
  (reduces : direct_positivity_reduct declarations (trans (mkApps (tFix ds idx) args)) = Some raw) :
  ∥ ∑ result, positivity_step Σ Γ (mkApps (tFix ds idx) args) result ∥.
Proof.
  destruct (annotated_mkApps_head typed) as [V fixTyped].
  destruct (PCUICFixArgumentRelevance.annotated_fix_inversion fixTyped)
    as [d [s [declared [_ [_ guarded]]]]].
  destruct (PCUICFixArgumentRelevance.wf_fixpoint_binder guarded declared) as [na binder].
  rw trans_mkApps direct_positivity_reduct_fix /direct_positivity_fix
    (trans_fix_relevance _ _ _ _ declared binder) trans_unfold_fix in reduces.
  destruct (binder_relevance na) eqn:rel;
    destruct (unfold_fix ds idx) as [[narg body]|] eqn:unfolding; cbn [option_map fst snd] in reduces; try discriminate.
  assert (relevance : fix_recursive_relevance ds idx = Some Relevant).
  { unfold fix_recursive_relevance. now rw declared binder /= rel. }
  assert (narg = d.(rarg)) as ->.
  { unfold unfold_fix in unfolding. rw declared in unfolding. congruence. }
  rw nth_error_map in reduces.
  destruct (nth_error args d.(rarg)) as [a|] eqn:selected; cbn [option_map fst snd] in reduces; try discriminate.
  destruct (PCUICFixArgumentRelevance.fix_argument_inductive wfΣ hInj hNorm typed declared selected)
    as [ind' [u' [pars' typedArg]]].
  pose proof (argUnlifted := typed_inductive_unlifted typedArg).
  destruct (AstUtils.decompose_app (trans a.(aa_arg))) as [head arguments] eqn:decomposed.
  destruct head; try (cbn [fst] in reduces).
  all: try match type of reduces with
  | context [direct_positivity_select _ _ _] =>
    rw direct_positivity_select_nth nth_error_map selected /= in reduces;
    destruct (direct_positivity_reduct declarations (trans a.(aa_arg))) as [a'|] eqn:step;
      [|discriminate];
    destruct (recurse _ _ _ selected argUnlifted step) as [[result reduction]];
    destruct (nth_error_split_at args d.(rarg) a selected) as [shape length];
    apply sq; rw {1}shape; eexists; eapply pos_fix_arg; eassumption
  end.
  destruct (positivity_spine_argument _ _ _ _ _ _ typed selected) as [argument sorted].
  destruct (template_trans_constructor_inv wfΣ hInj hNorm argument decomposed) as [source [shape erased]].
  apply sq. eexists. eapply pos_fix; [exact relevance|exact unfolding|].
  unfold is_constructor. rw nth_error_map selected. cbn [option_map].
  change (isConstruct_app a.(aa_arg) = true). rw shape. reflexivity.
Qed.

Lemma direct_positive_progress t : forall Γ T raw,
  typing Σ Γ t T -> spine_unlifted t -> direct_positivity_reduct declarations (trans t) = Some raw ->
  ∥ ∑ result, positivity_step Σ Γ t result ∥.
Proof.
  induction t as [t ih] using (well_founded_induction (well_founded_ltof term size)).
  intros Γ T raw typed unlifted reduces.
  destruct (fix_spine t) eqn:fixhead.
  - unfold fix_spine in fixhead.
    destruct (decompose_app t) as [head args] eqn:spine.
    destruct head; try discriminate fixhead.
    pose proof (decompose_app_inv spine) as shape. subst t.
    eapply direct_positive_fix_progress; [exact typed| |exact reduces].
    intros n a answer selected unlifted' step.
    eapply ih; [| |exact unlifted'|exact step].
    + unfold ltof. rw size_mkApps.
      pose proof (nth_error_size (annot_size size) selected). unfold annot_size in *. lia.
    + exact (positivity_spine_argument _ _ _ _ _ _ typed selected).1.
  - destruct t as [n|name|e args|s|su su' U|na sa sb A B|na sa sb A B b|na sb b A body B|
      na sa sb A B f a|kn inst|ind inst args|ind k inst args|ci p c brs|
      pr inst pars s c|ds idx|ds idx|prim].
    all: try (cbn [trans direct_positivity_reduct] in reduces; discriminate).
    all: try (unfold spine_unlifted in unlifted; cbn in unlifted; contradiction).
    + apply sq. eexists. apply pos_zeta.
    + rw fix_spine_app in fixhead. rw spine_unlifted_app in unlifted.
      destruct (isLambda f) eqn:lambda.
      * destruct f; try discriminate lambda. apply sq. eexists. apply pos_beta.
      * cbn [trans] in reduces.
        rw (direct_positivity_reduct_app declarations (trans f) [trans a]
          ltac:(now rw (direct_positivity_fix_head_trans f unlifted))
          (direct_positive_ordinary_head f lambda (spine_unlifted_head f unlifted))) in reduces.
        destruct (direct_positivity_reduct declarations (trans f)) as [f'|] eqn:step; [|discriminate].
        destruct (ih f ltac:(unfold ltof; cbn; lia) Γ _ _ (annotated_app_head typed) unlifted step)
          as [[result reduction]].
        apply sq. eexists. now apply pos_step_app.
    + destruct (inversion_tConst typed) as [cb [local [declared consistent]]].
      pose proof (template_positivity_constant Σ declarations view kn cb declared) as lookup.
      cbn [trans direct_positivity_reduct] in reduces. rw lookup in reduces.
      change (option_map (subst_instance inst) (option_map trans cb.(cst_body)) = Some raw) in reduces.
      destruct cb.(cst_body) as [body|] eqn:defined; [|discriminate].
      apply sq. eexists. eapply pos_delta.
      * exact (declared_constant_to_gen (wfΣ := wfΣ) declared).
      * exact defined.
      * exact (declared_constant_closed_body _ _ _ _ wfΣ declared defined).
    + destruct args; discriminate reduces.
    + destruct args; discriminate reduces.
    + destruct (ComputationalSoundness.annotated_case_parts typed)
        as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
      destruct (template_positivity_eliminable Σ declarations view _ _ _ declared
        (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
        as [rawmd [rawid [[block body] lookup]]].
      cbn [trans direct_positivity_reduct] in reduces. rw lookup in reduces.
      rw (template_translated_relevance _ _ _ _ _ _ body) in reduces.
      destruct id.(ind_relevance) eqn:relevance; [|discriminate].
      destruct (AstUtils.decompose_app (trans c)) as [head args] eqn:spine.
      destruct head.
      all: try (destruct (direct_positivity_reduct declarations (trans c)) as [c'|] eqn:step;
        [|discriminate];
        destruct (ih c ltac:(unfold ltof; cbn; lia) Γ _ _ scrutinee (typed_inductive_unlifted scrutinee) step) as [[result reduction]];
        apply sq; eexists; eapply pos_step_case;
        [exact (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) declared))
        |exact relevance|exact reduction]).
      destruct (eqb_spec ind ci.(ci_ind)); [subst ind|discriminate].
      destruct (template_trans_constructor_inv wfΣ hInj hNorm scrutinee spine) as [source [shape erased]].
      subst c. apply sq. exact (direct_positive_iota_progress _ _ _ _ _ _ _ _ _ _ typed declared relevance).
    + destruct (annotated_projection_inversion typed) as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
      cbn [trans direct_positivity_reduct] in reduces.
      destruct (AstUtils.decompose_app (trans c)) as [head args] eqn:spine.
      destruct head.
      all: try (destruct (direct_positivity_reduct declarations (trans c)) as [c'|] eqn:step;
        [|discriminate];
        destruct (ih c ltac:(unfold ltof; cbn; lia) Γ _ _ scrutinee (typed_inductive_unlifted scrutinee) step) as [[result reduction]];
        apply sq; eexists; exact (pos_step_proj Σ Γ _ _ _ _ _ _ reduction)).
      * destruct (eqb_spec ind pr.(proj_ind)); [subst ind|discriminate].
        destruct idx; [|discriminate].
        destruct (template_trans_constructor_inv wfΣ hInj hNorm scrutinee spine) as [source [shape erased]].
        subst c. cbn in reduces. rw -erased nth_error_map in reduces.
        destruct (nth_error source (pr.(proj_npars) + pr.(proj_arg))) as [a|] eqn:selected; [|discriminate].
        apply sq. eexists. exact (pos_proj Σ Γ _ _ _ _ _ _ _ selected).
      * destruct (template_trans_cofix_spine_inv wfΣ hInj hNorm scrutinee ltac:(apply PCUICConversionChain.chain_nil) spine) as [source [arguments [[shape definitions] erased]]].
        subst c. rw -definitions trans_unfold_cofix in reduces.
        destruct (unfold_cofix source idx) as [[narg body]|] eqn:unfolding; [|discriminate].
        apply sq. eexists. exact (pos_cofix_proj Σ Γ _ _ _ _ _ _ _ _ _ unfolding).
    + destruct prim as [tag value]. destruct value; discriminate reduces.
Qed.

Theorem direct_positivity_reduct_sound Γ t T raw
  (typed : typing Σ Γ t T) (unlifted : spine_unlifted t)
  (reduces : direct_positivity_reduct declarations (trans t) = Some raw) :
  ∥ ∑ result, positivity_step Σ Γ t result * (trans result = raw) ∥.
Proof.
  destruct (direct_positive_progress t Γ T raw typed unlifted reduces) as [[result step]].
  pose proof (direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ step _ typed) as simulated.
  rw reduces in simulated. injection simulated as same.
  apply sq. exists result. split; [exact step|symmetry; exact same].
Qed.
End Reflection.
