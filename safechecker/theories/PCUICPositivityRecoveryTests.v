(* Distributed under the terms of the MIT license. *)
(** Positive telescopes with let-bound occurrences in application caches. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICNormalCertificate PCUICDeepNormal PCUICDeepNormalDeterminism.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec PCUICAnnotatedTypingBoundary
  PCUICAnnotatedSpine PCUICWfUniverses.
From MetaRocq.SafeChecker Require Import PCUICPositivityCheck PCUICConstructorType
  PCUICCacheArguments TemplateAnnotationSearch PCUICSafeConversion TemplateBidirectional PCUICPositivityPreservation.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Derive Signature for positive_cstr_arg.

Module LetCodomain.
Definition level1 := Sort.super Sort.type0.
Definition kn : kername := (MPfile ["PositivityRecovery"], "I").
Definition na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition body : one_inductive_body :=
  {| ind_name := "I"; ind_indices := []; ind_sort := level1;
     ind_type := tSort level1; ind_type_sort := (Sort.super level1);
     ind_kelim := Some IntoAny; ind_ctors := []; ind_projs := [];
     ind_relevance := Relevant |}.
Definition block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_params := [];
     ind_bodies := [body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition self := tInd (mkInd kn 0) (abstract_ind_instance block) [].

(** [let z : Type₁ := I in Type₀] reduces to [Type₀]. Positivity
    permits this occurrence of [I], since the value of [z] is unused. *)
Definition codomain := tLetIn na (Sort.super level1) self (tSort level1)
  (tSort Sort.type0) (tSort level1).
Definition function_type := tProd na level1 level1 (tSort Sort.type0) codomain.
Definition source_application := tApp na level1 level1
  (tSort Sort.type0) (tSort Sort.type0) (tRel 0) (tRel 1).
Definition copied_application := tApp na level1 level1
  (tSort Sort.type0) codomain (tRel 0) (tRel 1).
Definition fields application :=
  [vass na Sort.type0 application;
   vass na level1 function_type;
   vass na level1 (tSort Sort.type0)].
Definition constructor_type application :=
  cstr_canonical (abstract_ind_instance block) kn 0 [] (fields application) [] level1.
Definition accepted t :=
  match check_positive_cstr (empty_global_env, Monomorphic_ctx) kn block 20 0 [] t with
  | Some _ => true | None => false end.

Example original_telescope_is_positive : accepted (constructor_type source_application) = true.
Proof. reflexivity. Qed.

Example copied_codomain_preserves_positivity : accepted (constructor_type copied_application) = true.
Proof. reflexivity. Qed.

Example application_erasure_is_unchanged : trans source_application = trans copied_application.
Proof. reflexivity. Qed.

Example eliminating_the_cached_let_restores_positivity :
  accepted (constructor_type (tApp na level1 level1 (tSort Sort.type0)
    (subst [self] 0 (tSort Sort.type0)) (tRel 0) (tRel 1))) = true.
Proof. reflexivity. Qed.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (w : wf Σ).

(** Both choices of application caches are permitted by the typing rules.
    The source may use the codomain after zeta conversion; inference copies
    the codomain before that conversion. *)
Lemma both_application_caches_are_typable Γ f a
    (head : typing Σ Γ f function_type)
    (argument : typing Σ Γ a (tSort Sort.type0)) :
  typing Σ Γ (tApp na level1 level1 (tSort Sort.type0)
    (tSort Sort.type0) f a) (tSort Sort.type0) *
  typing Σ Γ (tApp na level1 level1 (tSort Sort.type0)
    codomain f a) (subst [a] 0 codomain).
Proof.
  destruct (annotated_typing_boundary (wfΣ := w) head) as [s product_typed].
  pose proof (domain := annotated_prod_decl product_typed).
  pose proof (codomain_typed := recovered_product_codom product_typed).
  assert (normalized_codomain : typing Σ (Γ ,, vass na level1 (tSort Sort.type0))
    (tSort Sort.type0) (tSort level1)).
  { apply type_Sort; [exact (typing_wf_local codomain_typed)|apply wf_sort_type0]. }
  assert (converted : cumulSpec0 typing Σ
    (Γ ,, vass na level1 (tSort Sort.type0)) Conv codomain (tSort Sort.type0)
      (tSort level1)).
  { destruct (annotated_let_body codomain_typed) as [definition body_typed].
    eapply cumul_zeta; [exact definition|exact body_typed|].
    apply type_Sort; [exact (typing_wf_local body_typed)|apply wf_sort_super; apply wf_sort_type0]. }
  assert (product_conversion : cumulSpec0 typing Σ Γ Conv function_type
    (tProd na level1 level1 (tSort Sort.type0) (tSort Sort.type0))
    (tSort (Sort.sort_of_product level1 level1))).
  { eapply cumul_Prod; try reflexivity; try (apply wf_sort_super; apply wf_sort_type0).
    - exact domain.
    - apply cumul_Refl. exact (unlift_TypUniv domain).
    - exact converted. }
  assert (normalized_head : typing Σ Γ f
    (tProd na level1 level1 (tSort Sort.type0) (tSort Sort.type0))).
  { eapply type_Cumul; [exact head| |exact product_conversion].
    now apply type_Prod. }
  split; eapply type_App; eassumption.
Qed.
End Typing.
End LetCodomain.

Module NestedLetCodomain.
Definition codomain := tProd LetCodomain.na LetCodomain.level1 LetCodomain.level1
  (tSort Sort.type0) LetCodomain.codomain.
Definition function_type := tProd LetCodomain.na LetCodomain.level1 LetCodomain.level1
  (tSort Sort.type0) codomain.
Definition normalized_codomain := tProd LetCodomain.na LetCodomain.level1 LetCodomain.level1
  (tSort Sort.type0) (tSort Sort.type0).
Fixpoint nested depth :=
  match depth with
  | 0 => LetCodomain.codomain
  | S depth => tProd LetCodomain.na LetCodomain.level1 LetCodomain.level1
      (tSort Sort.type0) (nested depth)
  end.
Fixpoint normalized depth :=
  match depth with
  | 0 => tSort Sort.type0
  | S depth => tProd LetCodomain.na LetCodomain.level1 LetCodomain.level1
      (tSort Sort.type0) (normalized depth)
  end.
End NestedLetCodomain.

Module LetDomain.
Import LetCodomain.
Definition function_type := tProd na level1 level1 codomain (tSort Sort.type0).
Definition value := tLambda na level1 level1 (tSort Sort.type0)
  (tSort Sort.type0) (tRel 0).
Definition application domain := tApp na level1 level1 domain
  (tSort Sort.type0) (tRel 1) (tRel 0).
Definition fields application :=
  [vass na Sort.type0 application;
   vass na level1 (tSort Sort.type0);
   vdef na level1 value function_type].
Definition constructor_type application :=
  cstr_canonical (abstract_ind_instance block) kn 0 [] (fields application) [] level1.

Example original_definition_telescope_is_positive :
  accepted (constructor_type (application (tSort Sort.type0))) = true.
Proof. reflexivity. Qed.

Example copying_the_domain_preserves_positivity :
  accepted (constructor_type (application codomain)) = true.
Proof. reflexivity. Qed.
End LetDomain.

Section NeutralCacheReduction.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥).

Definition neutral_cache_context :=
  [vass LetCodomain.na LetCodomain.level1 LetCodomain.function_type;
   vass LetCodomain.na LetCodomain.level1 (tSort Sort.type0)].

(** The traversal is exercised with two shallow head steps per node: the
    typing evidence the pass threads is never inspected, so it stays abstract. *)
Context (typed : typed_term (Σ := Σ) neutral_cache_context LetCodomain.copied_application).
Definition reduced_neutral_cache :=
  reduce_cache_argument wfΣ hInj (fun Γ t _ => reduce_head (Σ := Σ) 2 Γ t)
    5 neutral_cache_context LetCodomain.copied_application typed.

Example neutral_application_cache_preserves_its_subjects :
  reduced_neutral_cache = LetCodomain.source_application.
Proof. reflexivity. Qed.

Example neutral_application_cache_reduction_restores_positivity :
  LetCodomain.accepted (LetCodomain.constructor_type reduced_neutral_cache) = true.
Proof. reflexivity. Qed.
End NeutralCacheReduction.

Section ProductExposure.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
  (w : ∥ wf Σ ∥) (inj : ∥ Property1 Σ ∥)
  (norm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (comparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Abbreviation normalize := (principal_head_exposure w inj norm comparison).

Definition exposed_codomain {Γ raw} (result : product_term (Σ := Σ) Γ raw) : term :=
  result.π2.π2.π2.π2.π2.π1.

(** The executable exposure removes the unused let before application
    recovery copies its codomain. It computes with the checker's certified
    exposure, whose assumptions stay abstract. *)
Example exposed_product_removes_unused_let Γ raw f
    (certificate : ∥ typing Σ Γ f LetCodomain.function_type *
      TemplateBidirectional.template_adaptation raw (trans f) ∥) result
    (found : expose_product w inj normalize
      (existT _ f (existT _ LetCodomain.function_type certificate)) = Some result) :
  exposed_codomain result = tSort Sort.type0.
Proof.
  pose proof (data := f_equal (option_map (@exposed_codomain Γ raw)) found).
  change (Some (tSort Sort.type0) = Some (exposed_codomain result)) in data.
  now injection data.
Qed.

Example recovered_unused_let_constructor_is_positive Γ raw f
    (certificate : ∥ typing Σ Γ f LetCodomain.function_type *
      TemplateBidirectional.template_adaptation raw (trans f) ∥) result
    (found : expose_product w inj normalize
      (existT _ f (existT _ LetCodomain.function_type certificate)) = Some result) :
  LetCodomain.accepted (LetCodomain.constructor_type
    (tApp LetCodomain.na LetCodomain.level1 LetCodomain.level1
      (tSort Sort.type0) (exposed_codomain result) (tRel 0) (tRel 1))) = true.
Proof.
  rw (exposed_product_removes_unused_let Γ raw f certificate result found).
  reflexivity.
Qed.

Example exposed_product_removes_nested_unused_let Γ raw f
    (certificate : ∥ typing Σ Γ f NestedLetCodomain.function_type *
      TemplateBidirectional.template_adaptation raw (trans f) ∥) result
    (found : expose_product w inj normalize
      (existT _ f (existT _ NestedLetCodomain.function_type certificate)) = Some result) :
  exposed_codomain result = NestedLetCodomain.normalized_codomain.
Proof.
  pose proof (data := f_equal (option_map (@exposed_codomain Γ raw)) found).
  change (Some NestedLetCodomain.normalized_codomain = Some (exposed_codomain result)) in data.
  now injection data.
Qed.

Example nested_recovered_cache_has_no_inductive_occurrence Γ raw f
    (certificate : ∥ typing Σ Γ f NestedLetCodomain.function_type *
      TemplateBidirectional.template_adaptation raw (trans f) ∥) result
    (found : expose_product w inj normalize
      (existT _ f (existT _ NestedLetCodomain.function_type certificate)) = Some result) :
  no_ind_occ LetCodomain.kn (exposed_codomain result) = true.
Proof.
  rw (exposed_product_removes_nested_unused_let Γ raw f certificate result found).
  reflexivity.
Qed.

Example shallow_fuel_does_not_limit_cache_product_depth Γ raw f
    (certificate : ∥ typing Σ Γ f
      (tProd LetCodomain.na LetCodomain.level1 LetCodomain.level1
        (tSort Sort.type0) (NestedLetCodomain.nested 12)) *
      TemplateBidirectional.template_adaptation raw (trans f) ∥) result
    (found : expose_product w inj normalize
      (existT _ f (existT _
        (tProd LetCodomain.na LetCodomain.level1 LetCodomain.level1
          (tSort Sort.type0) (NestedLetCodomain.nested 12)) certificate)) = Some result) :
  exposed_codomain result = NestedLetCodomain.normalized 12.
Proof.
  pose proof (data := f_equal (option_map (@exposed_codomain Γ raw)) found).
  change (Some (NestedLetCodomain.normalized 12) = Some (exposed_codomain result)) in data.
  now injection data.
Qed.
Definition exposed_domain {Γ raw} (result : product_term (Σ := Σ) Γ raw) : term :=
  result.π2.π2.π2.π2.π1.

Example exposed_product_removes_unused_domain_let Γ raw f
    (certificate : ∥ typing Σ Γ f LetDomain.function_type *
      template_adaptation raw (trans f) ∥) result
    (found : expose_product w inj normalize
      (existT _ f (existT _ LetDomain.function_type certificate)) = Some result) :
  exposed_domain result = tSort Sort.type0.
Proof.
  pose proof (data := f_equal (option_map (@exposed_domain Γ raw)) found).
  change (Some (tSort Sort.type0) = Some (exposed_domain result)) in data.
  now injection data.
Qed.

Example recovered_unused_domain_let_constructor_is_positive Γ raw f
    (certificate : ∥ typing Σ Γ f LetDomain.function_type *
      template_adaptation raw (trans f) ∥) result
    (found : expose_product w inj normalize
      (existT _ f (existT _ LetDomain.function_type certificate)) = Some result) :
  LetCodomain.accepted (LetDomain.constructor_type
    (LetDomain.application (exposed_domain result))) = true.
Proof.
  rw (exposed_product_removes_unused_domain_let Γ raw f certificate result found).
  reflexivity.
Qed.
End ProductExposure.

Section ApplicationRecovery.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
  (w : ∥ wf Σ ∥) (inj : ∥ Property1 Σ ∥)
  (normalization : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (comparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw)).
Local Abbreviation normalize := (principal_head_exposure w inj normalization comparison).

Example recovered_application_passes_positivity Γ (hw : ∥ wf_local Σ Γ ∥)
    (head_certificate : ∥ typing Σ Γ (tRel 0) LetCodomain.function_type *
      template_adaptation (Ast.tRel 0) (trans (tRel 0)) ∥)
    (argument_certificate : ∥ typing Σ Γ (tRel 1) (tSort Sort.type0) *
      template_adaptation (Ast.tRel 1) (trans (tRel 1)) ∥)
    (argument_found : infer Γ hw (Ast.tRel 1) =
      Some (existT _ (tRel 1) (existT _ (tSort Sort.type0) argument_certificate))) :
  match apply_arguments w inj normalization comparison normalize infer Γ hw
    (Ast.tRel 0) (existT _ (tRel 0) (existT _ LetCodomain.function_type head_certificate))
    [Ast.tRel 1] with
  | Some result => LetCodomain.accepted (LetCodomain.constructor_type result.π1) = true
  | None => False
  end.
Proof.
  cbn [apply_arguments]. rw argument_found. reflexivity.
Qed.
Example recovered_application_domain_passes_positivity Γ (hw : ∥ wf_local Σ Γ ∥)
    (head_certificate : ∥ typing Σ Γ (tRel 1) LetDomain.function_type *
      template_adaptation (Ast.tRel 1) (trans (tRel 1)) ∥)
    (argument_certificate : ∥ typing Σ Γ (tRel 0) (tSort Sort.type0) *
      template_adaptation (Ast.tRel 0) (trans (tRel 0)) ∥)
    (argument_found : infer Γ hw (Ast.tRel 0) =
      Some (existT _ (tRel 0) (existT _ (tSort Sort.type0) argument_certificate))) :
  match apply_arguments w inj normalization comparison normalize infer Γ hw
    (Ast.tRel 1) (existT _ (tRel 1) (existT _ LetDomain.function_type head_certificate))
    [Ast.tRel 0] with
  | Some result => LetCodomain.accepted (LetDomain.constructor_type result.π1) = true
  | None => False
  end.
Proof.
  cbn [apply_arguments]. rw argument_found. reflexivity.
Qed.
End ApplicationRecovery.
