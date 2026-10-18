(* Distributed under the terms of the MIT license. *)
(** Finite reader plans for retained neutral endpoints. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping
 PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICCases.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
 TemplateConversionReaderPlan TemplateConversionHeadProgress TemplateConversionFixProgress
 TemplateConversionSingletonProgress TemplateConversionEnvironment TemplateConversionHeadReduction
 TemplateMetadataCompleteness TemplateFixpointCompleteness
 PCUICCertifiedHeadComputation.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Import ComputationalSoundness.

Section NeutralPlans.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition template_neutral_finite_plan_statement (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_whne Γ t => forall T, typing Σ Γ t T ->
   option ({queries : list (template_packed_query (Σ := Σ)) &
     template_queries_complete declarations universes queries ->
     template_neutral_endpoint_progress (declarations := declarations) universes Γ t})
 | _ => unit
 end.

Definition template_certified_neutral_finite_plan j (cert : C.certified_derivation Σ j) :
 template_neutral_finite_plan_statement j.
Proof.
 induction cert; cbn [template_neutral_finite_plan_statement] in *; try exact tt.
 - intros T typed. refine (Some ([]; _)). intro ready.
   apply template_neutral_endpoint_spine. intro args.
   destruct (nth_error Γ i) as [decl|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   exact (template_assumption_spine_eventually (declarations := declarations) universes Γ i decl args selected empty).
 - intros T typed. refine (Some ([]; _)). intro ready.
   apply template_neutral_endpoint_spine. intro args.
   exact (template_axiom_spine_eventually wfΣ translated universes Γ c u decl args d e).
 - intros T typed. destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   destruct (IHcert _ function) as [[queries run]|]; [|exact None].
   refine (Some (queries; _)). intro ready. destruct (run ready) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   cbn [trans]. rw AstUtils.mkApps_app. exact (spine e (trans a :: args)).
 - intros U typed. destruct (IHcert T t) as [[queries run]|]; [|exact None].
   refine (Some (queries; _)). intro ready. destruct (run ready) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   exact (template_relevant_case_spine_eventually wfΣ translated universes Γ ci p c brs mdecl idecl args
     d e cert bare).
 - intros T typed. destruct T;
     try (lazymatch type of typed with
       | typing _ _ _ (tSort _) => fail
       | _ => exact None
       end).
   pose (plan := template_certified_singleton_plan wfΣ hInj hNorm translated d).
   destruct (template_singleton_type_guard_finite_plan wfΣ hInj hNorm hComparison translated
     (computational_case_data wfΣ Γ ci p c brs d) typed plan) as [queries run].
   refine (Some (queries; _)). intro ready. destruct (run ready) as [readers compared].
   pose proof (bare := template_certified_singleton_stuck_progress wfΣ hInj hNorm hComparison
     guards compatible translated d plan cert1 cert2 e readers compared).
   apply template_neutral_endpoint_spine. intro args.
   apply template_ordinary_spine_eventually; try reflexivity. exact bare.
 - intros T typed. refine (Some ([]; _)). intro ready.
   apply template_neutral_endpoint_spine. intro args. subst brs.
   exact (template_empty_case_spine_eventually wfΣ translated universes Γ ci p c mdecl idecl args d e e0).
 - intros T typed.
   destruct (annotated_projection_inversion typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   destruct (IHcert _ scrutinee) as [[queries run]|]; [|exact None].
   refine (Some (queries; _)). intro ready. destruct (run ready) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   exact (template_projection_spine_eventually (Σ := Σ) (declarations := declarations)
     universes Γ p u pars s c args cert bare).
 - intros T typed. refine (Some ([]; _)). intro ready.
   change (template_neutral_endpoint_progress (declarations := declarations) universes Γ (mkApps (tFix mfix idx) [])).
   apply template_fix_endpoint_spine. exists 1. intros [|fuel] enough; [lia|reflexivity].
 - intros T typed. refine (Some ([]; _)). intro ready. apply template_fix_endpoint_spine.
   exact (template_short_fix_eventually (declarations := declarations) universes Γ mfix idx args narg fn e e0).
 - intros T typed.
   destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rw nth_error_map selected in e0. discriminate e0. }
   rw nth_error_map selected in e0. injection e0 as <-.
   destruct (annotated_mkApps_argument typed selected) as [argument sorted].
   destruct (IHcert _ argument) as [[queriesA runA]|]; [|exact None].
   destruct (template_fix_stuck_finite_plan wfΣ hInj (declarations := declarations) universes Γ mfix idx args T narg fn
     annot _ typed e selected argument cert) as [queriesR runR].
   refine (Some (queriesA ++ queriesR; _)). intro ready. apply template_fix_endpoint_spine.
   apply (runR (template_queries_right _ _ _ _ ready)).
   exact (runA (template_queries_left _ _ _ _ ready)).1.
 - intros T typed.
   destruct (template_fix_irrelevant_finite_plan wfΣ hInj (declarations := declarations) universes Γ mfix idx args T narg fn
     a Targ typed e e0 t i) as [queries run].
   refine (Some (queries; _)). intro ready. apply template_fix_endpoint_spine. exact (run ready).
Defined.


Definition template_type_endpoint_finite_plan {Γ A n s}
 (normal : C.deep_type_whnf Σ Γ A n s) :
 option ({queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   eventually (fun fuel => template_whnf declarations universes fuel
     (trans_local Γ) (trans A) = Some (trans A))}).
Proof.
 unfold C.deep_type_whnf in normal. depelim normal.
 - refine (Some ([]; _)). intro ready. exists 1. intros [|fuel] enough; [lia|reflexivity].
 - refine (Some ([]; _)). intro ready. exists 1. intros [|fuel] enough; [lia|reflexivity].
 - refine (Some ([]; _)). intro ready. exists 2. intros [|[|fuel]] enough; try lia.
   exact (template_whnf_inductive universes fuel Γ i u args).
 - destruct (template_certified_neutral_finite_plan _ normal1 _ t) as [[queries run]|]; [|exact None].
   exact (Some (queries; fun ready => (run ready).1)).
Defined.

(** Primitive prefixes can end at a neutral whose argument readers still
    have pending queries. Keep those queries instead of requiring an already
    computed endpoint bound. *)
Definition template_query_neutral_frontier {Γ A s}
 (source : template_type_query (Σ := Σ) Γ A s) :
 option ({queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   template_query_complete declarations universes (template_pack_query source)}).
Proof.
 destruct source as [H n reduction normal].
 unfold C.deep_red_type in reduction. depelim reduction.
 destruct (template_certified_red_progress wfΣ hInj declarations universes translated _ reduction1)
   as [prefix|]; [|exact None].
 destruct (template_type_endpoint_finite_plan normal) as [[queries run]|]; [|exact None].
 refine (Some (queries; _)). intro ready. exact (prefix _ (run ready)).
Defined.

(** One proof-planning entry point combines immediately solved queries,
    retained singleton steps, and primitive prefixes with neutral endpoints. *)
Definition template_query_reader_expansion {Γ A s}
 (source : template_type_query (Σ := Σ) Γ A s) :
 option ({queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   template_query_complete declarations universes (template_pack_query source)}).
Proof.
 destruct (template_query_immediate wfΣ hInj hNorm declarations universes translated source) as [complete|].
 - exact (Some ([]; fun _ => complete)).
 - destruct (template_query_singleton_expansion wfΣ hInj hNorm hComparison guards compatible translated source)
     as [[B [target [smaller plan]]]|].
   + exact (Some plan).
   + exact (template_query_neutral_frontier source).
Defined.

Lemma template_neutral_irrelevant_fix_plan_available Γ ds idx args narg body a Targ T
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (argument : typing Σ Γ a.(aa_arg) Targ) (irrelevant : is_irrelevant typing Σ Γ Targ)
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T) :
 {plan : _ & template_certified_neutral_finite_plan _
   (C.dn_whne_fix_irrel Σ Γ ds idx args narg body a Targ unfolded selected argument irrelevant)
   T typed = Some plan}.
Proof.
 cbv beta iota zeta delta [template_certified_neutral_finite_plan C.certified_derivation_rect
   C.certified_derivation_rec].
 destruct (template_fix_irrelevant_finite_plan wfΣ hInj (declarations := declarations) universes Γ ds idx args T
   narg body a Targ typed unfolded selected argument irrelevant).
 eexists. reflexivity.
Qed.

End NeutralPlans.
