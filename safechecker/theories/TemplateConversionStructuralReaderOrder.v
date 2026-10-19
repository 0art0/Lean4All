(* Distributed under the terms of the MIT license. *)
(** Source-structural reader bounds, including syntax erased in proof forms. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
 TemplateConversionReaderPlan TemplateConversionReaderOrder TemplateConversionNeutralReaderOrder
 TemplateConversionInference TemplateConversionInferenceSoundness TemplateConversionLiteralReader
 TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section QueryFreeReaders.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Lemma template_zero_reader_plan_complete Γ t :
 template_reader_plan_below (Σ := Σ) declarations universes 0 Γ t ->
 template_reader_complete Σ declarations universes Γ t.
Proof.
 intros [plan bounded]. exists (plan_type _ _ _ _ plan). split.
 - exact (plan_typing _ _ _ _ plan).
 - apply (plan_reads _ _ _ _ plan). intros query selected.
   specialize (bounded query selected). exfalso. lia.
Qed.
End QueryFreeReaders.

Section StructuralReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

(** A lambda reads its body, without reading its domain or cached codomain.
    Keeping the body's bound is useful when the whole function is erased. *)
Theorem template_lambda_reader_plan_below bound Γ na sa sb A B body T
 (typed : typing Σ Γ (tLambda na sa sb A B body) T)
 (prior : template_reader_plan_below (Σ := Σ) declarations universes bound
   (Γ ,, vass na sa A) body) :
 template_reader_plan_below (Σ := Σ) declarations universes bound Γ
   (tLambda na sa sb A B body).
Proof.
 destruct (inversion_tLambda typed) as [judge [cached original]].
 destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
 destruct prior as [[X inferred queries run] bounded].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
 unshelve eexists.
 - refine {| plan_type := tProd na sa sX A X;
     plan_typing := template_lambda_retyping wfΣ hInj hNorm domain relevance cached original sortedX inferred;
     plan_queries := queries |}.
   intro ready. exact (template_infer_lambda_eventually declarations universes Γ na sa sb A B body X sX
     (run ready)).
 - exact bounded.
Qed.

(** The let reader uses the open body and substitutes into its inferred
    type. It does not infer or evaluate the bound value. *)
Theorem template_let_reader_plan_below bound Γ na sa value A body B T
 (typed : typing Σ Γ (tLetIn na sa value A body B) T)
 (prior : template_reader_plan_below (Σ := Σ) declarations universes bound
   (Γ ,, vdef na sa value A) body) :
 template_reader_plan_below (Σ := Σ) declarations universes bound Γ
   (tLetIn na sa value A body B).
Proof.
 destruct (inversion_tLetIn typed) as [sortB [judge [cached original]]].
 destruct judge as [value_typed [sx [domain [same relevance]]]]. cbn in same. subst sx.
 destruct prior as [[X inferred queries run] bounded].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
 unshelve eexists.
 - refine {| plan_type := subst0 [value] X;
     plan_typing := template_let_retyping wfΣ hInj hNorm domain relevance value_typed
       cached original sortedX inferred;
     plan_queries := queries |}.
   intro ready. exact (template_infer_let_eventually declarations universes Γ na sa value A body B X
     (run ready)).
 - exact bounded.
Qed.

(** A lambda application adds no product-exposure query: its inferred
    function type is already a product. The argument is not traversed.
    Consequently the body's query bound suffices regardless of domain size. *)
Theorem template_beta_reader_plan_below bound Γ na sa sb A B na' sa' sb' A' B' body arg T
 (typed : typing Σ Γ (tApp na sa sb A B (tLambda na' sa' sb' A' B' body) arg) T)
 (prior : template_reader_plan_below (Σ := Σ) declarations universes bound
   (Γ ,, vass na' sa' A') body) :
 template_reader_plan_below (Σ := Σ) declarations universes bound Γ
   (tApp na sa sb A B (tLambda na' sa' sb' A' B' body) arg).
Proof.
 destruct (inversion_App_parts typed) as [old_domain [old_codomain [function argument]]].
 destruct (inversion_tLambda function) as [judge [cached original]].
 destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
 destruct prior as [[X inferred queries run] bounded].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
 pose proof (new_function := template_lambda_retyping wfΣ hInj hNorm
   domain relevance cached original sortedX inferred).
 unshelve eexists.
 - refine {| plan_type := subst0 [arg] X;
     plan_typing := template_application_retyping wfΣ hInj function argument new_function;
     plan_queries := queries |}.
   intro ready.
   destruct (template_infer_lambda_eventually declarations universes Γ na' sa' sb' A' B' body X sX
     (run ready)) as [bound_f read_function].
   exists (S (S bound_f)). intros [|[|fuel]] enough; try lia.
   apply (@template_infer_trans_application declarations universes (S fuel) Γ na sa sb A B
     (tLambda na' sa' sb' A' B' body) arg (tProd na' sa' sX A' X) na' sa' sX A' X).
   + apply read_function. cbn [trans Ast.isApp]. lia.
   + reflexivity.
 - exact bounded.
Qed.

Corollary template_beta_reader_complete_from_body Γ na sa sb A B na' sa' sb' A' B' body arg T
 (typed : typing Σ Γ (tApp na sa sb A B (tLambda na' sa' sb' A' B' body) arg) T) :
 template_reader_complete Σ declarations universes (Γ ,, vass na' sa' A') body ->
 template_reader_complete Σ declarations universes Γ
   (tApp na sa sb A B (tLambda na' sa' sb' A' B' body) arg).
Proof.
 intro body_complete. apply template_zero_reader_plan_complete.
 apply (template_beta_reader_plan_below 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ typed).
 now apply template_reader_plan_below_complete.
Qed.
End StructuralReaders.

(** A family of proof sources with arbitrarily many ignored applications.
    The reader traverses their lambda bodies but never reads the arguments
    or normalizes the binder domains. *)
Fixpoint template_ignored_reader_source (na : aname) (A value : Ast.term) depth index : Ast.term :=
 match depth with
 | 0 => Ast.tRel index
 | S depth => Ast.tApp
     (Ast.tLambda na A (template_ignored_reader_source na A value depth (S index))) [value]
 end.

Section IgnoredArguments.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (na : aname) (A value P : Ast.term)
 (lift_type : forall n, Ast.lift n 0 P = P)
 (substitute_type : Ast.subst0 [value] P = P).

Theorem template_ignored_reader_source_bound depth : forall fuel Γ index name,
 nth_error Γ index = Some (Ast.Env.vass name P) -> 2 * depth + 1 <= fuel ->
 template_infer declarations universes fuel Γ
   (template_ignored_reader_source na A value depth index) = Some P.
Proof.
 induction depth as [|depth ih]; intros fuel Γ index name selected enough.
 - destruct fuel as [|fuel]; [lia|].
   cbn [template_ignored_reader_source template_infer template_infer_step].
   now rw selected /= lift_type.
 - destruct fuel as [|[|fuel]]; try lia.
   cbn [template_ignored_reader_source template_infer template_infer_step template_apply_type].
   rw (ih fuel (Ast.Env.vass na A :: Γ) (S index) name selected ltac:(lia)).
   cbn [template_whnf template_apply_type]. exact (f_equal Some substitute_type).
Qed.

(** The automatic endpoint recognizer accepts the whole family, with no
    bound on its nesting depth. *)
Theorem template_ignored_reader_source_literal_bound depth : forall fuel Γ index name,
 nth_error Γ index = Some (Ast.Env.vass name P) -> 2 * depth + 1 <= fuel ->
 template_literal_infer declarations fuel Γ
   (template_ignored_reader_source na A value depth index) = Some P.
Proof.
 induction depth as [|depth ih]; intros fuel Γ index name selected enough.
 - destruct fuel as [|fuel]; [lia|].
   cbn [template_ignored_reader_source template_literal_infer template_infer_step template_stores_indices].
   now rw selected /= lift_type.
 - destruct fuel as [|[|fuel]]; try lia.
   cbn [template_ignored_reader_source template_literal_infer template_infer_step template_apply_type
     template_stores_indices].
   rw (ih fuel (Ast.Env.vass na A :: Γ) (S index) name selected ltac:(lia)).
   cbn [template_literal_type_head template_apply_type]. exact (f_equal Some substitute_type).
Qed.

Corollary template_ignored_reader_source_literal_height depth Γ index name
 (selected : nth_error Γ index = Some (Ast.Env.vass name P)) :
 template_literal_infer declarations
   (template_reader_height (template_ignored_reader_source na A value depth index)) Γ
   (template_ignored_reader_source na A value depth index) = Some P.
Proof.
 eapply template_literal_infer_height_suffices.
 exact (template_ignored_reader_source_literal_bound depth (2 * depth + 1)%nat
   Γ index name selected (Nat.le_refl _)).
Qed.
End IgnoredArguments.
