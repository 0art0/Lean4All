(* Distributed under the terms of the MIT license. *)
(** Typed source witnesses and uniform budgets for head contractions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAstUtils PCUICCases PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICClosedTyp
  PCUICAnnotatedProjection PCUICAnnotatedTypingUnique PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalSound PCUICNormalInjectivity
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound PCUICNormalCertificate.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness TemplateConversionEnvironment
  TemplateMetadataCompleteness.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** No typing premise is built into a contraction. In particular the two
    annotation caches of a beta redex need not agree. *)
Inductive template_head_contraction {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
  term -> term -> Type :=
| template_head_local i d body :
    nth_error Γ i = Some d -> d.(decl_body) = Some body ->
    template_head_contraction Σ Γ (tRel i) (lift (S i) 0 body)
| template_head_delta kn inst cb body :
    declared_constant Σ kn cb -> cb.(cst_body) = Some body ->
    template_head_contraction Σ Γ (tConst kn inst) (subst_instance inst body)
| template_head_zeta na sA a A body B :
    template_head_contraction Σ Γ (tLetIn na sA a A body B) (subst0 [a] body)
| template_head_beta na sa sb A B na' sa' sb' A' B' body a :
    template_head_contraction Σ Γ
      (tApp na sa sb A B (tLambda na' sa' sb' A' B' body) a) (subst0 [a] body)
| template_head_cofix_projection p u pars s ds idx args narg fn :
    unfold_cofix ds idx = Some (narg, fn) ->
    template_head_contraction Σ Γ
      (tProj p u pars s (mkApps (tCoFix ds idx) args))
      (tProj p u pars s (mkApps fn args))
| template_head_constructor_projection p u pars s args inst arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    template_head_contraction Σ Γ
      (tProj p u pars s (tConstruct p.(proj_ind) 0 inst args)) arg.

Inductive template_head_contractions {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
  term -> term -> Type :=
| template_head_done t : template_head_contractions Σ Γ t t
| template_head_next t u v : template_head_contraction Σ Γ t u ->
    template_head_contractions Σ Γ u v -> template_head_contractions Σ Γ t v.

(** Extract the primitive head contractions from a retained reduction.
    Reductions needing argument inspection, congruence or singleton guards
    are left for their corresponding progress proofs. *)
Section ExtractTrace.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Definition template_primitive_step {Γ t u} (step : TypingCertificates.whred1 Σ Γ t u) :
 option (template_head_contraction Σ Γ t u).
Proof.
 unfold TypingCertificates.whred1 in step. depelim step.
 - refine (Some _). constructor.
 - refine (Some _). constructor.
 - refine (Some _). destruct (nth_error Γ i) as [d|] eqn:selected; [|discriminate e].
   cbn in e. injection e as body_equal.
   exact (template_head_local Σ Γ i d body selected body_equal).
 - refine (Some _). econstructor; eassumption.
 - exact None.
 - exact None.
 - refine (Some _). econstructor; eassumption.
 - refine (Some _). econstructor; eassumption.
 - exact None.
 - exact None.
 - exact None.
 - exact None.
 - exact None.
Defined.

(** Erasure flattens application spines. Beta and constructor fixpoint steps
    retain their outer arguments when dispatching on the flattened head. *)
Inductive template_spine_contraction (Γ : context) : term -> term -> Type :=
| template_spine_contraction_intro na sa sb A B body a args :
    template_spine_contraction Γ
      (mkApps (tLambda na sa sb A B body) (a :: args))
      (mkApps (subst0 [a.(aa_arg)] body) args)
| template_spine_contraction_fix ds idx args narg body a Targ :
    unfold_fix ds idx = Some (narg, body) ->
    nth_error args narg = Some a ->
    isConstruct_app a.(aa_arg) = true ->
    typing Σ Γ a.(aa_arg) Targ ->
    is_relevant typing Σ Γ Targ ->
    template_fix_relevance (map template_erased_definition ds) idx = Some Relevant ->
    template_spine_contraction Γ
      (mkApps (tFix ds idx) args) (mkApps body args).

Definition template_spine_contraction_statement (j : TypingCertificates.normalization_judgment) : Type :=
 match j with
 | TypingCertificates.nj_step Γ t u => option (template_spine_contraction Γ t u)
 | _ => unit
 end.
Definition template_spine_contraction_certificate j (cert : TypingCertificates.certified_derivation Σ j) :
 template_spine_contraction_statement j.
Proof.
 induction cert; cbn [template_spine_contraction_statement] in *; try exact tt.
 - exact (Some (template_spine_contraction_intro Γ na' sA' sB' A' B' b
     (mk_app_annot na sA sB A B a) [])).
 - exact None.
 - exact None.
 - exact None.
 - exact None.
 - exact None.
 - exact None.
 - exact None.
 - refine (Some (template_spine_contraction_fix Γ mfix idx args narg fn a Targ e e1 _ t0 i _)).
   + unfold is_constructor in e0. now rw nth_error_map e1 in e0.
   + destruct i as [s [sorted relevant]].
     rw (template_fix_relevance_typed wfΣ hInj t e e1 t0 sorted). now rw relevant.
 - exact None.
 - destruct IHcert as [spine|]; [|exact None].
   destruct spine as [lna lsa lsb LA LB body first args|ds idx args narg body selected Targ unfolded found constructor typed relevant fixrel].
   + refine (Some _).
     change (template_spine_contraction Γ
       (mkApps (mkApps (tLambda lna lsa lsb LA LB body) (first :: args))
         [mk_app_annot na sA sB A B a])
       (mkApps (mkApps (subst0 [first.(aa_arg)] body) args)
         [mk_app_annot na sA sB A B a])).
     rw -!mkApps_app.
     exact (template_spine_contraction_intro Γ lna lsa lsb LA LB body first
       (args ++ [mk_app_annot na sA sB A B a])).
   + refine (Some _).
     change (template_spine_contraction Γ
       (mkApps (mkApps (tFix ds idx) args) [mk_app_annot na sA sB A B a])
       (mkApps (mkApps body args) [mk_app_annot na sA sB A B a])).
     rw -!mkApps_app.
     eapply template_spine_contraction_fix; try eassumption.
     assert (inside : narg < #|args|) by (apply nth_error_Some; rw found; discriminate).
     rw nth_error_app1; assumption.
 - exact None.
 - exact None.
Defined.
End ExtractTrace.

Section HeadSimulation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** Projection typing forces agreement of the two universe instances. This
    check is not needed in the raw projection evaluator. *)
Lemma template_projection_instance_agreement {Γ p u pars s args inst T}
  (typed : typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 inst args)) T) :
  normal_form_eqb Σ (normal_instance u) (normal_instance inst) = true.
Proof.
  destruct (annotated_projection_inversion typed)
    as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
  pose proof (constructor := declared_projection_constructor' declared).
  destruct (ComputationalSoundness.typing_principal scrutinee) as [A [head [principal chain]]].
  assert (shape : A = tInd p.(proj_ind) inst (List.firstn (context_assumptions md.(ind_params)) args)).
  { rw (head_type_unique wfΣ head (head_Construct Σ Γ p.(proj_ind) 0 inst args md id cd constructor)).
    rw /cstr_node_type /cstr_node_indices (ComputationalSoundness.record_cstr_indices_nil wfΣ declared) /= app_nil_r.
    reflexivity. }
  rw shape in principal, chain.
  destruct (annotated_typing_boundary principal) as [sleft sorted_left].
  destruct (annotated_typing_boundary scrutinee) as [sright sorted_right].
  pose proof (converted := ComputationalSoundness.chain_comparison_at_sort wfΣ chain sorted_left).
  destruct (property1_ind_injective hInj Γ p.(proj_ind) inst u
    (List.firstn (context_assumptions md.(ind_params)) args) pars sleft sright sleft
    sorted_left sorted_right converted) as [md' [id' [declared' [cu [cu' [instances arguments]]]]]].
  apply normal_form_eqb_sym. apply (normal_instance_eqb_spec Σ). exact instances.
Qed.

Theorem template_head_contraction_sound {Γ t u A}
  (step : template_head_contraction Σ Γ t u) (typed : typing Σ Γ t A) :
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  destruct step.
  - eapply ComputationalSoundness.rel_step_comparison_sound; [exact wfΣ| |exact typed].
    now rw e /= e0.
  - exact (ComputationalSoundness.constant_step_comparison_sound wfΣ d e typed).
  - exact (ComputationalSoundness.let_step_comparison_sound wfΣ typed).
  - exact (ComputationalSoundness.beta_step_comparison_injective wfΣ hInj typed).
  - exact (ComputationalSoundness.cofix_projection_comparison_sound wfΣ typed e).
  - pose proof (instances := template_projection_instance_agreement typed).
    eapply (ComputationalSoundness.proj_step_comparison_injective wfΣ hInj);
      [exact e|exact instances|exact typed|].
    eapply (ComputationalSoundness.projected_field_retyping wfΣ hInj); eassumption.
Qed.

Theorem template_head_contractions_sound {Γ t u}
  (steps : template_head_contractions Σ Γ t u) :
  forall A, typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  induction steps as [t|t u v step steps ih]; intros A typed.
  - now apply cumul_Refl.
  - pose proof (converted := template_head_contraction_sound step typed).
    eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact converted|].
    exact (ih A (cumul_typing wfΣ _ Conv _ _ _ converted).2).
Qed.

Context {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison).

Lemma template_whnf_cofix_spine n Γ ds idx args :
  template_whnf declarations universes (S (S n)) (trans_local Γ)
    (trans (mkApps (tCoFix ds idx) args)) = Some (trans (mkApps (tCoFix ds idx) args)).
Proof. rw trans_mkApps. destruct args; reflexivity. Qed.

Lemma template_whnf_projection_next fuel Γ p c :
  template_whnf declarations universes (S fuel) Γ (Ast.tProj p c) =
  match template_whnf declarations universes fuel Γ c with
  | Some c' => let '(head, args) := AstUtils.decompose_app c' in
    match head with
    | Ast.tConstruct ind _ _ =>
      if eqb ind p.(proj_ind) then
        match nth_error args (p.(proj_npars) + p.(proj_arg)) with
        | Some field => template_whnf declarations universes fuel Γ field
        | None => None end else None
    | Ast.tCoFix defs k =>
      match template_unfold true defs k with
      | Some (_, body) => template_whnf declarations universes fuel Γ (Ast.tProj p (Ast.mkApps body args))
      | None => None end
    | _ => Some (Ast.tProj p c') end
  | None => None end.
Proof. reflexivity. Qed.

Lemma template_constructor_projection_compute {Γ p u pars s args inst arg}
  (selected : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg) n :
  template_whnf declarations universes (S (S (S n))) (trans_local Γ)
    (trans (tProj p u pars s (tConstruct p.(proj_ind) 0 inst args))) =
  template_whnf declarations universes (S (S n)) (trans_local Γ) (trans arg).
Proof.
  change (template_whnf declarations universes (S (S (S n))) (trans_local Γ)
    (Ast.tProj p (trans (tConstruct p.(proj_ind) 0 inst args))) =
    template_whnf declarations universes (S (S n)) (trans_local Γ) (trans arg)).
  rw template_whnf_projection_next.
  assert (exposed : template_whnf declarations universes (S (S n)) (trans_local Γ)
    (trans (tConstruct p.(proj_ind) 0 inst args)) = Some (trans (tConstruct p.(proj_ind) 0 inst args))).
  { destruct args; reflexivity. }
  rw exposed. cbn [trans].
  rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl).
  rw ReflectEq.eqb_refl nth_error_map selected. reflexivity.
Qed.

Lemma template_cofix_projection_compute {Γ p u pars s ds idx args narg fn}
  (unfolded : unfold_cofix ds idx = Some (narg, fn)) n :
  template_whnf declarations universes (S (S (S n))) (trans_local Γ)
    (trans (tProj p u pars s (mkApps (tCoFix ds idx) args))) =
  template_whnf declarations universes (S (S n)) (trans_local Γ)
    (trans (tProj p u pars s (mkApps fn args))).
Proof.
  change (template_whnf declarations universes (S (S (S n))) (trans_local Γ)
    (Ast.tProj p (trans (mkApps (tCoFix ds idx) args))) =
    template_whnf declarations universes (S (S n)) (trans_local Γ)
      (Ast.tProj p (trans (mkApps fn args)))).
  rw template_whnf_projection_next.
  rw template_whnf_cofix_spine trans_mkApps.
  cbn [trans]. rw (AstUtils.decompose_app_mkApps (Ast.tCoFix _ _) _ eq_refl).
  rw trans_unfold_cofix unfolded /= trans_mkApps. reflexivity.
Qed.

(** Scrutinee exposure and reduction of the selected field may use different
    bounds. The maximum suffices for the enclosing projection. *)
Lemma template_projection_constructor_eventually {Γ p u pars s c args inst arg} result
  (selected : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg) :
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans c) = Some (trans (tConstruct p.(proj_ind) 0 inst args))) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans arg) = Some result) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tProj p u pars s c)) = Some result).
Proof.
  intros exposed reduced.
  destruct (eventually_pair _ _ exposed reduced) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [head field].
  change (template_whnf declarations universes (S fuel) (trans_local Γ)
    (Ast.tProj p (trans c)) = Some result).
  rw template_whnf_projection_next head. cbn [trans].
  rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl).
  rw ReflectEq.eqb_refl nth_error_map selected /=. exact field.
Qed.

Lemma template_projection_cofix_eventually {Γ p u pars s c ds idx args narg fn} result
  (unfolded : unfold_cofix ds idx = Some (narg, fn)) :
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans c) = Some (trans (mkApps (tCoFix ds idx) args))) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tProj p u pars s (mkApps fn args))) = Some result) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tProj p u pars s c)) = Some result).
Proof.
  intros exposed reduced.
  destruct (eventually_pair _ _ exposed reduced) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [head continuation].
  change (template_whnf declarations universes (S fuel) (trans_local Γ)
    (Ast.tProj p (trans c)) = Some result).
  rw template_whnf_projection_next head trans_mkApps.
  cbn [trans]. rw (AstUtils.decompose_app_mkApps (Ast.tCoFix _ _) _ eq_refl).
  rw trans_unfold_cofix unfolded /=.
  change (template_whnf declarations universes fuel (trans_local Γ)
    (Ast.tProj p (Ast.mkApps (trans fn) (map (fun a => trans a.(aa_arg)) args))) = Some result).
  now rw -trans_mkApps.
Qed.

(** Exposing a cofixpoint application needs two units of fuel. Every
    contraction then consumes one unit before reducing its result. *)
Lemma template_head_contraction_compute {Γ t u}
  (step : template_head_contraction Σ Γ t u) n :
  template_whnf declarations universes (S (S (S n))) (trans_local Γ) (trans t) =
  template_whnf declarations universes (S (S n)) (trans_local Γ) (trans u).
Proof.
  destruct step.
  - exact (template_whnf_trans_local_definition declarations universes (S (S n)) Γ i d body e e0).
  - exact (template_whnf_trans_constant wfΣ translated universes (S (S n)) Γ kn inst cb body d e).
  - exact (template_whnf_trans_let declarations universes (S (S n)) Γ na sA a A body B).
  - rw trans_subst. reflexivity.
  - exact (template_cofix_projection_compute e n).
  - exact (template_constructor_projection_compute e n).
Qed.

Theorem template_head_contractions_eventually {Γ t u}
  (steps : template_head_contractions Σ Γ t u) raw :
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans u) = Some raw) ->
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans t) = Some raw).
Proof.
  induction steps as [t|t u v step steps ih]; intro complete; [exact complete|].
  destruct (ih complete) as [bound exposed].
  exists (S (Nat.max 2 bound)). intros [|[|[|n]]] enough; try lia.
  rw (template_head_contraction_compute step n). apply exposed. lia.
Qed.

Corollary template_head_contractions_sort {Γ C s}
  (steps : template_head_contractions Σ Γ C (tSort s)) :
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tSort s))).
Proof.
  apply (template_head_contractions_eventually steps).
  exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Corollary template_head_contractions_product {Γ C na sa sb A B}
  (steps : template_head_contractions Σ Γ C (tProd na sa sb A B)) :
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tProd na sa sb A B))).
Proof.
  apply (template_head_contractions_eventually steps).
  exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Lemma template_whnf_inductive n Γ ind inst args :
  template_whnf declarations universes (S (S n)) (trans_local Γ) (trans (tInd ind inst args)) =
    Some (trans (tInd ind inst args)).
Proof. destruct args; reflexivity. Qed.

Lemma template_whnf_constructor n Γ ind k inst args :
  template_whnf declarations universes (S (S n)) (trans_local Γ) (trans (tConstruct ind k inst args)) =
    Some (trans (tConstruct ind k inst args)).
Proof. destruct args; reflexivity. Qed.

Corollary template_head_contractions_inductive {Γ C ind inst args}
  (steps : template_head_contractions Σ Γ C (tInd ind inst args)) :
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tInd ind inst args))).
Proof.
  apply (template_head_contractions_eventually steps).
  exists 2. intros [|[|fuel]] enough; try lia. apply template_whnf_inductive.
Qed.

(** These corollaries discharge the semantic and computational exposure
    premises together, at the fixed type returned by the reader. *)
Theorem template_sort_reader_from_head_contractions {Γ A C s}
  (typed : typing Σ Γ A C)
  (steps : template_head_contractions Σ Γ C (tSort s)) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans A) = Some (trans C)) ->
  template_sort_complete Σ declarations universes Γ A.
Proof.
  intro complete.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [r sorted].
  exact (template_sort_complete_from_reader wfΣ declarations universes Γ A C s r typed
    (template_head_contractions_sound steps _ sorted) complete (template_head_contractions_sort steps)).
Qed.

Theorem template_application_reader_from_head_contractions
  {Γ na sa sb A B na' sa' sb' A' B' f a C}
  (old_head : typing Σ Γ f (tProd na sa sb A B))
  (argument : typing Σ Γ a A) (inferred : typing Σ Γ f C)
  (steps : template_head_contractions Σ Γ C (tProd na' sa' sb' A' B')) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans f) = Some (trans C)) ->
  template_reader_complete Σ declarations universes Γ (tApp na sa sb A B f a).
Proof.
  intro complete.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [r sorted].
  pose proof (converted := template_head_contractions_sound steps _ sorted).
  assert (exposed : typing Σ Γ f (tProd na' sa' sb' A' B')).
  { eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted]. }
  exact (template_application_reader_complete wfΣ hInj declarations universes old_head argument exposed
    complete (template_head_contractions_product steps)).
Qed.
End HeadSimulation.
