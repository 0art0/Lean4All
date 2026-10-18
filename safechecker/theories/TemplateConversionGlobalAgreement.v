(* Distributed under the terms of the MIT license. *)
(** Declarative agreement for saturated inductive and constructor comparisons. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICEquality PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence.


From MetaRocq.SafeChecker Require Import TemplateConversionArgumentTypes TemplateConversionPositive TemplateConversionReadiness.


From MetaRocq.SafeChecker Require Import TemplateConversionGlobalPositive.
From MetaRocq.PCUIC Require Import PCUICSubstCongr.
Section DeclaredArgumentAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.

Theorem template_compare_declared_arguments_agree args : forall Γ C other answer,
 template_argument_types Σ Γ C args -> template_argument_types Σ Γ C other ->
 All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other ->
 template_compare_argument_spine head sort_of compare (trans_local Γ) (trans C)
   (map trans args) (map trans other) = Some answer -> answer = true.
Proof.
 induction args as [|a args ih]; intros Γ C other answer left right pairs computed; depelim pairs.
 - now injection computed.
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (template_argument_types_sorted wfΣ left) as [sortC sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   destruct (template_argument_types_expose wfΣ hInj left converted) as [typed_a tail_left].
   destruct (template_argument_types_expose wfΣ hInj right converted) as [typed_b tail_right].
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   pose proof (domain := conv_boundary_vass_typ (inversion_tProd sortedH).1).
   rw -erasedA in computed.
   destruct (sort_of (trans_local Γ) (trans A)) as [read_sa|] eqn:read_domain; [|discriminate].
   destruct (sorts _ _ _ _ domain read_domain) as [domain_read].
   destruct (compare (trans_local Γ) (trans A) read_sa (trans a) (trans y))
     as [accepted|] eqn:compared; [|discriminate].
   destruct s as [X arguments].
   pose proof (atA := conv_retarget (wfΣ := wfΣ) arguments typed_a).
   pose proof (yes := complete _ _ _ _ _ _ domain_read typed_a typed_b atA compared). subst accepted.
   pose proof (codomain := inversion_Prod_codom sortedH).
   pose proof (type_agreement := conv_subst0 (wfΣ := wfΣ) codomain typed_b typed_a
     (cumul_Sym typing Σ Γ Conv _ _ _ atA)).
   pose proof (tail_right' := template_argument_types_convert wfΣ type_agreement tail_right).
   rw -erasedB -(trans_subst B [a] 0) in computed.
   exact (ih Γ (subst0 [a] B) l' answer tail_left tail_right' pairs computed).
Qed.
End DeclaredArgumentAgreement.

Lemma template_global_heads_agree {cf : checker_flags} {Σ : global_env_ext}
 declarations fuel Γ h g answer
 (agreement : template_global_head_agree Σ h g)
 (computed : template_compare_neutral declarations (template_constraint_universes Σ) fuel Γ h g = Some answer) :
 answer = true.
Proof.
 destruct h; destruct g; try contradiction agreement;
   destruct agreement as [family instances]; subst ind0.
 all: try (destruct instances as [index instances]; subst idx0).
 all: destruct fuel as [|fuel].
 all: cbn [template_compare_neutral] in computed;
   fold template_compare_neutral template_compare_worker template_whnf template_infer template_sort in computed.
 all: destruct (TemplateSyntacticComparison.template_syntax_equal _ _ _); [now injection computed|].
 all: try discriminate.
 all: rw ReflectEq.eqb_refl ?Nat.eqb_refl /= in computed.
 all: change ((template_constraint_universes Σ).(template_instance_compare) u u0 = Some answer) in computed.
 all: rw template_constraint_instance_eqb in computed.
 all: assert (accepted : normal_form_eqb Σ (normal_instance u) (normal_instance u0) = true)
   by (now apply normal_instance_eqb_spec).
 all: rw accepted in computed; now injection computed.
Qed.

Section GlobalSpineAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations) (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.

Theorem template_neutral_declared_spines_agree {Γ h g args other answer}
 (left_head : template_global_head h = true) (right_head : template_global_head g = true)
 (agreement : template_global_head_agree Σ h g)
 (pairs : All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other)
 (readers : forall raw, infer (trans_local Γ) h = Some raw ->
   ∥ ∑ C, (trans C = raw) * (template_argument_types Σ Γ C args * template_argument_types Σ Γ C other) ∥)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (Ast.mkApps h (map trans args)) (Ast.mkApps g (map trans other)) = Some answer) : answer = true.
Proof.
 destruct args as [|a args]; depelim pairs.
 - exact (template_global_heads_agree declarations (S n) _ _ _ _ agreement computed).
 - rw (template_global_mkApps h _ _ left_head) (template_global_mkApps g _ _ right_head)
     template_neutral_application_next in computed.
   fold (map trans args) (map trans l') in computed.
   destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
     (Ast.tApp h (trans a :: map trans args)) (Ast.tApp g (trans y :: map trans l')));
     [now injection computed|].
   destruct (template_compare_neutral declarations universes n (trans_local Γ) h g)
     as [metadata|] eqn:checked_heads; [|discriminate].
   pose proof (yes := template_global_heads_agree declarations n _ _ _ _ agreement checked_heads). subst metadata.
   destruct (infer (trans_local Γ) h) as [rawC|] eqn:read; [|discriminate].
   destruct (readers _ eq_refl) as [[C [erased [walk_left walk_right]]]].
   rw -erased in computed.
   eapply template_compare_declared_arguments_agree;
     [exact wfΣ|exact hInj|exact heads|exact sorts|exact complete|exact walk_left|exact walk_right| |exact computed].
   now constructor.
Qed.
End GlobalSpineAgreement.

Section SourceGlobalAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Theorem template_neutral_inductives_agree {Γ ind u v args other A B md id answer}
 (left : typing Σ Γ (tInd ind u args) A) (right : typing Σ Γ (tInd ind v other) B)
 (declared : declared_inductive Σ ind md id)
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (pairs : All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tInd ind u args)) (trans (tInd ind v other)) = Some answer) : answer = true.
Proof.
 destruct (inversion_tInd left) as [md0 [id0 [context [declared0 [cu left_args]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [-> ->].
 destruct (inversion_tInd right) as [md0 [id0 [context' [declared1 [cv right_args]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared1)) as [-> ->].
 assert (back : cmp_universe_instance (compare_universe Σ Conv) v u) by (now symmetry).
 assert (right_at_left : ctx_inst (typing Σ) Γ other (List.rev (ind_telescope md id u))).
 { unfold ind_telescope in right_args |- *.
   exact (ctx_inst_instances (conv_boundary_ind_lookup (wfΣ := wfΣ) declared) cv cu back context
     (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) right_args). }
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared cu) as [telescope_wf sort_wf].
 pose proof (body_sorted := type_Sort Σ (Γ ,,, ind_telescope md id u)
   (subst_instance u id.(ind_sort)) telescope_wf sort_wf).
 pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
 pose proof (walk_left := template_argument_types_of_telescope wfΣ Γ _ _ _ args left_args arity_sorted).
 pose proof (walk_right := template_argument_types_of_telescope wfΣ Γ _ _ _ other right_at_left arity_sorted).

 eapply (template_neutral_declared_spines_agree wfΣ hInj declarations n heads sorts complete
   (h := Ast.tInd ind u) (g := Ast.tInd ind v) eq_refl eq_refl (conj eq_refl instances) pairs); [|exact computed].
 intros raw read. destruct n as [|m]; [discriminate read|].
 rw (template_infer_bare_inductive wfΣ translated universes m Γ ind u md id declared) in read.
 injection read as <-. sq. eexists. split; [rw (template_inductive_arity wfΣ declared); reflexivity|].
 exact (walk_left, walk_right).
Qed.
Theorem template_neutral_constructors_agree {Γ ind k u v args other A B md id cd answer}
 (left : typing Σ Γ (tConstruct ind k u args) A) (right : typing Σ Γ (tConstruct ind k v other) B)
 (declared : declared_constructor Σ (ind,k) md id cd)
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (pairs : All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tConstruct ind k u args)) (trans (tConstruct ind k v other)) = Some answer) : answer = true.
Proof.
 destruct (inversion_tConstruct left) as [md0 [id0 [cd0 [context [declared0 [cu left_args]]]]]].
 destruct (declared_constructor_inj
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [-> [-> <-]].
 destruct (inversion_tConstruct right) as [md0 [id0 [cd0 [context' [declared1 [cv right_args]]]]]].
 destruct (declared_constructor_inj
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared1)) as [-> [-> <-]].
 assert (back : cmp_universe_instance (compare_universe Σ Conv) v u) by (now symmetry).
 pose proof (right_at_left := ComputationalSoundness.constructor_telescope_at_compared_instance wfΣ
   declared right cu back).
 pose proof (body_sorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared cu).
 pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
 pose proof (walk_left := template_argument_types_of_telescope wfΣ Γ _ _ _ args left_args arity_sorted).
 pose proof (walk_right := template_argument_types_of_telescope wfΣ Γ _ _ _ other right_at_left arity_sorted).

 eapply (template_neutral_declared_spines_agree wfΣ hInj declarations n heads sorts complete
   (h := Ast.tConstruct ind k u) (g := Ast.tConstruct ind k v) eq_refl eq_refl (conj eq_refl (conj eq_refl instances)) pairs); [|exact computed].
 intros raw read. destruct n as [|m]; [discriminate read|].
 rw (template_infer_constructor_type wfΣ translated universes m Γ ind k u md id cd declared cu) in read.
 injection read as <-. sq. eexists. split; [rw (template_constructor_arity wfΣ declared); reflexivity|].
 exact (walk_left, walk_right).
Qed.
End SourceGlobalAgreement.
