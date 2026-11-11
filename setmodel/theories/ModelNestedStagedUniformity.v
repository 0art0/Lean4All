(* Distributed under the terms of the MIT license. *)
(** Semantic adapter for the staged declaration certificate of the uniform
    parameter refactor. The count is explicit here: this module does not change
    the AST, checker acceptance, or the existing completed opening relation.
    Unlike an output-producing abstraction, this certificate can stop at an
    SProp proof containing the owner. Its semantics is still independent of
    the candidate. No proof body is reduced. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICAnnotatedSpine PCUICTelescopeWf PCUICWfUniverses PCUICAnnotatedCumulTyping PCUICComparisonPositivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICConversionBoundary
  PCUICConversionChain PCUICAnnotatedTypingUnique.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityTransport PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedUniformCandidates.
Set Default Goal Selector "!".
Section Certificate.
Context (cmp : global_env_ext -> context -> term -> term -> term -> Type)
 (Σ : global_env_ext) (owner : inductive) (u : Instance.t) (n : nat).
Definition staged_proof Γ t := ∑ A, cmp Σ Γ  t t A * cmp Σ Γ  A A (tSort sSProp).
Inductive staged_uniform_source : list term -> context -> term -> Type :=
| sus_proof parameters Γ t : staged_proof Γ t -> staged_uniform_source parameters Γ t
| sus_closed parameters Γ t : no_ind_occ owner.(inductive_mind) t -> staged_uniform_source parameters Γ t
| sus_recursive parameters Γ args :
    nested_comparison_nonproof cmp Σ Γ (tInd owner u args) ->
    nested_comparison_uniform cmp Σ Γ (firstn n args) parameters ->
    All (no_ind_occ owner.(inductive_mind)) args ->
    staged_uniform_source parameters Γ (tInd owner u args)
| sus_inductive parameters Γ ind ui args :
    nested_comparison_nonproof cmp Σ Γ (tInd ind ui args) -> ind.(inductive_mind) <> owner.(inductive_mind) ->
    All (staged_uniform_source parameters Γ) args -> staged_uniform_source parameters Γ (tInd ind ui args)
| sus_product parameters Γ na sa sb A B :
    nested_comparison_nonproof cmp Σ Γ (tProd na sa sb A B) ->
    staged_uniform_source parameters Γ A ->
    staged_uniform_source (map (lift 1 0) parameters) (vass na sa A :: Γ) B ->
    staged_uniform_source parameters Γ (tProd na sa sb A B)
| sus_lambda parameters Γ na sa sb A B b :
    nested_comparison_nonproof cmp Σ Γ (tLambda na sa sb A B b) ->
    staged_uniform_source parameters Γ A ->
    staged_uniform_source (map (lift 1 0) parameters) (vass na sa A :: Γ) b ->
    staged_uniform_source parameters Γ (tLambda na sa sb A B b)
| sus_reduction parameters Γ t r : nested_comparison_nonproof cmp Σ Γ t ->
    positivity_red Σ Γ t r -> staged_uniform_source parameters Γ r -> staged_uniform_source parameters Γ t
| sus_up parameters Γ s s' A : nested_comparison_nonproof cmp Σ Γ (tUp s s' A) ->
    staged_uniform_source parameters Γ A -> staged_uniform_source parameters Γ (tUp s s' A)
| sus_upA parameters Γ T s' f : nested_comparison_nonproof cmp Σ Γ (tUpA T s' f) ->
    staged_uniform_source parameters Γ f -> staged_uniform_source parameters Γ (tUpA T s' f).
Lemma staged_abstraction_certificate marker : forall parameters Γ source output,
 comparison_abstract_nested_constructor cmp Σ owner marker u n parameters Γ source output ->
 staged_uniform_source parameters Γ source.
Proof.
 fix forget 5. intros parameters Γ source output checked.
 destruct checked as [parameters Γ t free|parameters Γ args relevant uniform free|
 parameters Γ ind ui args outputs relevant foreign children|
 parameters Γ na sa sb A B A' B' relevant domain body|
 parameters Γ na sa sb A B b A' b' relevant domain body|
 parameters Γ t r output relevant reduced rest|
 parameters Γ s s' A A' relevant rest|
 parameters Γ T s' f f' relevant rest].
 - now apply sus_closed.
 - apply sus_recursive; [exact relevant|exact uniform|exact (All_impl free (fun _ h => MRSquash.unbox h))].
 - apply sus_inductive; [exact relevant|exact foreign|].
   clear relevant. revert args outputs children. fix fields 3. intros args outputs children.
   destruct children; constructor; [eapply forget; eassumption|eapply fields; eassumption].
 - apply sus_product; [exact relevant|eapply forget; exact domain|eapply forget; exact body].
 - apply sus_lambda; [exact relevant|eapply forget; exact domain|eapply forget; exact body].
 - eapply sus_reduction; [exact relevant|exact reduced|eapply forget; exact rest].
 - apply sus_up; [exact relevant|eapply forget; exact rest].
 - apply sus_upA; [exact relevant|eapply forget; exact rest].
Qed.
End Certificate.
Module ModelNestedStagedUniformity (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedUniformCandidates.ModelNestedUniformCandidates Z C.
Import L.
Section Semantics.
Context {cf : checker_flags} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (valid : wf Σ)
 (injectivity : DeepTypeCtorInjStatement Σ) (heads : DeclarativeNeutralInjectivity Σ)
 {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 (g g' : genv)
 (sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 (sound' : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g' Γ  t u A)
 (owner : inductive) (u : Instance.t) (n : nat)
 (constants : forall c ui v, g.(g_const) c ui v ≡ g'.(g_const) c ui v)
 (outside : genv_agree (fun name => negb (owner.(inductive_mind) == name)) g g').
Lemma staged_proof_value Γ t (proof : staged_proof (convSpec0 typing) Σ Γ t) v E
 (hv : satisfies v (global_ext_constraints Σ)) (hE : sat_ctx g v E Γ) :
 interp g v E t ≡ ∅.
Proof.
 destruct proof as [A [typed sorted]].
 destruct (sound _ _ _ _ typed) as [term_sound].
 destruct (sound _ _ _ _ sorted) as [type_sound].
 have member := fstS (term_sound v E hv hE).
 have prop := fstS (type_sound v E hv hE).
 apply ZFinpower in prop. apply in_oneS. exact (prop _ member).
Qed.
Lemma staged_uniform_interpretation : forall parameters Γ source,
 staged_uniform_source (convSpec0 typing) Σ owner u n parameters Γ source ->
 forall T, typing Σ Γ source T -> forall v E,
 satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ -> sat_ctx g' v E Γ ->
 (forall args, g.(g_ind) owner u v (map (interp g v E) parameters ++ args) ≡
   g'.(g_ind) owner u v (map (interp g v E) parameters ++ args)) ->
 interp g v E source ≡ interp g' v E source.
Proof.
 fix walk 4. intros parameters Γ source certificate.
 destruct certificate as [parameters Γ t proof|parameters Γ t free|
 parameters Γ args relevant uniform free|parameters Γ ind ui args relevant foreign children|
 parameters Γ na sa sb A B relevant domain body|
 parameters Γ na sa sb A B b relevant domain body|
 parameters Γ t r relevant reduced rest|parameters Γ s s' A relevant rest|
 parameters Γ T0 s' f relevant rest]; intros T typed v E hv hE hE' slice.
 - destruct proof as [A [ht hA]].
   destruct (sound _ _ _ _ ht) as [left], (sound _ _ _ _ hA) as [left_type].
   destruct (sound' _ _ _ _ ht) as [right], (sound' _ _ _ _ hA) as [right_type].
   have lmem := fstS (left v E hv hE). have lprop := fstS (left_type v E hv hE).
   have rmem := fstS (right v E hv hE'). have rprop := fstS (right_type v E hv hE').
   apply ZFinpower in lprop,rprop. apply lprop,in_oneS in lmem. apply rprop,in_oneS in rmem.
   exact (trans lmem (sym rmem)).
 - exact (interp_genv_noocc _ _ _ _ _ _ constants outside free).
 - have prefix := nested_comparison_uniform_interpretation (Σ:=Σ) g sound _ _ _ uniform v E hv hE.
   assert (values : map (interp g v E) args ≡ map (interp g' v E) args).
   { apply map_eqS. eapply All_impl; [exact free|]. intros arg absent. constructor.
     exact (interp_genv_noocc _ _ _ _ _ _ constants outside absent). }
   assert (split_args : map (interp g v E) args ≡
     map (interp g v E) parameters ++ map (interp g v E) (skipn n args)).
   { refine (trans _ (fequal2 (@List.app ZFSet) prefix (eqS_refl _))).
     rw -map_app firstn_skipn. reflexivity. }
   cbn [interp]. refine (trans (fequal (g.(g_ind) owner u v) split_args) _).
   refine (trans (slice _) _). apply fequal. exact (trans (sym split_args) values).
 - have inputs := nested_ind_arguments_typed _ _ _ _ _ typed.
   assert (values : map (interp g v E) args ≡ map (interp g' v E) args).
   { clear relevant typed. revert args children inputs. fix fields 2. intros args children inputs.
     destruct children as [|a args one rest]; [reflexivity|].
     inversion inputs as [|? ? [A ht] tail]; subst. cbn. apply fequal2;
       [exact (walk _ _ _ one _ ht v E hv hE hE' slice)|exact (fields _ rest tail)]. }
   cbn [interp]. refine (trans (fequal (g.(g_ind) ind ui v) values) _).
   apply (fstS (sndS outside)). apply negb_true_iff.
   destruct (owner.(inductive_mind) == ind.(inductive_mind)) eqn:eq; [apply eqb_eq in eq; congruence|reflexivity].
 - have domtyped := unlift_TypUniv (annotated_prod_decl typed).
   have codtyped := inversion_Prod_codom typed.
   have dom := walk _ _ _ domain _ domtyped v E hv hE hE' slice.
   assert (cod : forall x, x ∈ interp g v E A -> interp g v (scons x E) B ≡ interp g' v (scons x E) B).
   { intros x hx. apply (walk _ _ _ body _ codtyped v (scons x E) hv).
     - split; [exact hE|split; [exact hx|exact ttS]].
     - split; [exact hE'|split; [exact (transpS (fun A => x ∈ A) dom hx)|exact ttS]].
     - intros args. have lifted := nested_marker_lifted_prefix g v parameters 1 E (scons x E) (fun _ => eqS_refl _).
       exact (trans (fequal (fun ps => g.(g_ind) owner u v (ps ++ args)) lifted)
         (trans (slice args) (sym (fequal (fun ps => g'.(g_ind) owner u v (ps ++ args)) lifted)))). }
   cbn [interp]. destruct (Sort.is_propositional sb); [apply propPi_ext|apply setPi_ext]; assumption.
 - destruct (ComputationalSoundness.annotated_lambda_parts typed) as [domtyped [codtyped bodytyped]].
   have dom := walk _ _ _ domain _ (unlift_TypUniv domtyped) v E hv hE hE' slice.
   cbn [interp]. destruct (Sort.is_propositional sb); [reflexivity|].
   apply lam_ext; [exact dom|]. intros x hx.
   apply (walk _ _ _ body _ bodytyped v (scons x E) hv).
   + split; [exact hE|split; [exact hx|exact ttS]].
   + split; [exact hE'|split; [exact (transpS (fun A => x ∈ A) dom hx)|exact ttS]].
   + intros args. have lifted := nested_marker_lifted_prefix g v parameters 1 E (scons x E) (fun _ => eqS_refl _).
     exact (trans (fequal (fun ps => g.(g_ind) owner u v (ps ++ args)) lifted)
       (trans (slice args) (sym (fequal (fun ps => g'.(g_ind) owner u v (ps ++ args)) lifted)))).
 - have compared := nested_head_reduction_comparison (gcc:=gcc) (pst:=@comparison_positivity_stable _ _ gcc) valid injectivity heads hNorm Γ t r reduced T typed.
   pose proof (conv_typing (gcc:=gcc) valid _  _ _ _ compared).2 as rtyped.
   destruct (sound _ _ _ _ compared) as [left], (sound' _ _ _ _ compared) as [right].
   exact (trans (sndS (left v E hv hE))
     (trans (walk _ _ _ rest _ rtyped v E hv hE hE' slice) (sym (sndS (right v E hv hE'))))).
 - (* lifts are semantically the identity (TO_REVIEW note 77) *)
   destruct (inversion_tUp typed) as [hA _]. cbn [interp].
   exact (walk _ _ _ rest _ hA v E hv hE hE' slice).
 - (* an arity lift is interpreted as its body *)
   destruct (ComputationalSoundness.inversion_tUpA_parts typed) as (na & sA & sB & A0 & B0 & s0 & sT & sU & eT & hf & _).
   cbn [interp]. exact (walk _ _ _ rest _ hf v E hv hE hE' slice).
Qed.
(** A constructor telescope is a type, not an opaque proof.  This semantic
    separation uses the already available comparison soundness, rather than
    normalization or evaluation of proof bodies. *)
(** Two types of one term are joined by a chain of conversions and lifts,
    and lifts are semantically the identity (TO_REVIEW note 77). *)
Lemma staged_chain_interpretation Γ X Y (chain : Chain Σ Γ X Y) v E
 (hv : satisfies v (global_ext_constraints Σ)) (hE : sat_ctx g v E Γ) :
 interp g v E X ≡ interp g v E Y.
Proof.
 induction chain as [X|X Y Z [s0 step] chain IH|X s0 s' Z h w l chain IH|X s0 s' Z h w l chain IH].
 - exact (eqS_refl _).
 - destruct (sound _ _ _ _ step) as [comparison].
   exact (trans (sndS (comparison v E hv hE)) IH).
 - cbn [interp] in IH. exact IH.
 - cbn [interp]. exact IH.
Qed.
Lemma staged_type_proof_conflict Γ t s
 (typed : typing Σ Γ t (tSort s)) (proof : staged_proof (convSpec0 typing) Σ Γ t)
 v E (hv : satisfies v (global_ext_constraints Σ)) (hE : sat_ctx g v E Γ) : FalseS.
Proof.
 destruct proof as [A [term proposition]].
 pose proof (conv_typing (gcc:=gcc) valid _  _ _ _ term).1 as typedA.
 pose proof (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort (gcc:=gcc) valid typed)) as sorted.
 pose proof (typing_unique valid Γ t _ _ typed typedA) as chain.
 destruct (sound _ _ _ _ proposition) as [prop_sound].
 have same := staged_chain_interpretation Γ _ _ chain v E hv hE.
 have small := fstS (prop_sound v E hv hE).
 apply ZFinpower in small.
 assert (inhabited : oneS ∈ interp_sort v s).
 { destruct s; cbn [interp_sort]; try apply oneS_in_univ;
     apply ZFinpower; intros x hx; exact hx. }
 have member := small oneS (transpS (fun X => oneS ∈ X) same inhabited).
 exact (singl_not_empty ∅ (fstS (in_oneS oneS) member)).
Qed.

Theorem staged_uniform_observation : forall parameters Γ source,
 staged_uniform_source (convSpec0 typing) Σ owner u n parameters Γ source ->
 forall s, typing Σ Γ source (tSort s) -> nested_constructor_telescope owner source ->
 forall v E values result,
 satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ -> sat_ctx g' v E Γ ->
 (forall args, g.(g_ind) owner u v (map (interp g v E) parameters ++ args) ≡
   g'.(g_ind) owner u v (map (interp g v E) parameters ++ args)) ->
 nested_constructor_observation g v E source values result ↔
 nested_constructor_observation g' v E source values result.
Proof.
 fix walk 4. intros parameters Γ source certificate.
 destruct certificate as [parameters Γ t proof|parameters Γ t free|
 parameters Γ args relevant uniform free|parameters Γ ind ui args relevant foreign children|
 parameters Γ na sa sb A B relevant domain body|
 parameters Γ na sa sb A B b relevant domain body|
 parameters Γ t r relevant reduced rest|parameters Γ s0 s' A relevant rest|
 parameters Γ T0 s' f relevant rest]; intros s typed shape v E values result hv hE hE' slice.
 - destruct (staged_type_proof_conflict Γ t s typed proof v E hv hE).
 - exact (uniform_observation_noocc g g' owner.(inductive_mind) constants outside v t E values result free).
 - assert (same : map (interp g v E) args ≡ map (interp g' v E) args).
   { apply map_eqS. eapply All_impl; [exact free|]. intros arg absent. constructor.
     exact (interp_genv_noocc _ _ _ _ _ _ constants outside absent). }
   cbn [nested_constructor_observation]. split; intros [empty indices]; split; try exact empty.
   + exact (trans (sym same) indices).
   + exact (trans same indices).
 - clear walk. inversion shape; subst. contradiction.
 - inversion shape; subst.
   have domtyped := unlift_TypUniv (annotated_prod_decl typed).
   have codtyped := inversion_Prod_codom typed.
   have dom := staged_uniform_interpretation _ _ _ domain _ domtyped v E hv hE hE' slice.
   assert (bodies : forall x xs, x ∈ interp g v E A ->
     nested_constructor_observation g v (scons x E) B xs result ↔
     nested_constructor_observation g' v (scons x E) B xs result).
   { intros x xs hx. apply (walk _ _ _ body sb codtyped); [assumption|exact hv| | |].
     - split; [exact hE|split; [exact hx|exact ttS]].
     - split; [exact hE'|split; [exact (transpS (fun A => x ∈ A) dom hx)|exact ttS]].
     - intros args. have lifted := nested_marker_lifted_prefix g v parameters 1 E (scons x E) (fun _ => eqS_refl _).
       exact (trans (fequal (fun ps => g.(g_ind) owner u v (ps ++ args)) lifted)
         (trans (slice args) (sym (fequal (fun ps => g'.(g_ind) owner u v (ps ++ args)) lifted)))). }
   destruct values as [|x xs]; cbn [nested_constructor_observation]; [split; exact (fun bad => bad)|].
   split; intros [member tail].
   + split; [exact (transpS (fun A => x ∈ A) dom member)|exact (fstS (bodies x xs member) tail)].
   + have original := transpS (fun A => x ∈ A) (sym dom) member.
     split; [exact original|exact (sndS (bodies x xs original) tail)].
 - clear walk. inversion shape.
 - have compared := nested_head_reduction_comparison (gcc:=gcc) (pst:=@comparison_positivity_stable _ _ gcc) valid injectivity heads hNorm Γ t r reduced (tSort s) typed.
   pose proof (conv_typing (gcc:=gcc) valid _  _ _ _ compared).2 as rtyped.
   have rshape := nested_constructor_telescope_reduction Σ Γ owner t r reduced shape.
   have same := walk _ _ _ rest s rtyped rshape v E values result hv hE hE' slice.
   have left := nested_observation_reduction Σ Γ owner t r reduced shape g v E values result.
   have right := nested_observation_reduction Σ Γ owner t r reduced shape g' v E values result.
   split; intro h.
   + exact (sndS right (fstS same (fstS left h))).
   + exact (sndS left (sndS same (fstS right h))).
 - clear walk. inversion shape.
 - clear walk. inversion shape.
Qed.
End Semantics.
Section Checked.
Context {cf : checker_flags} univs retro kn (md : mutual_inductive_body) rest (φ : universes_decl)
 (wfbase : wf (mk_global_env univs rest retro)) (fresh : fresh_global kn rest)
 (modeled : env_model (mk_global_env univs rest retro))
 (legal : on_udecl univs md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (mk_global_env univs rest retro,md.(ind_universes)) kn md).
Let base := mk_global_env univs rest retro.
Let stage := mk_global_env univs ((kn,InductiveDecl (arities_decl md))::rest) retro.
Let Σ := (stage,φ).
Context (R : vfam) (invariant : vfam_inv R)
 (small : forall u v j body args,
   consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
   nth_error md.(ind_bodies) j = Some body -> Sort.is_propositional body.(ind_sort) = false ->
   pars_fit (gAr rest kn md R) md (subst_instance_valuation u v) args ->
   fib (bbnd md (subst_instance_valuation u v)) (R (subst_instance_valuation u v)) j args ∈
     𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort))).
Context (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}.
Theorem staged_checked_source_locality j u n variables Γ source T
 (abstraction : staged_uniform_source (convSpec0 typing) Σ (mkInd kn j) u n (map tRel variables) Γ source)
 (typed : typing Σ Γ source T) (count : n = #|variables|)
 (original_context : Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true) Γ)
 v E (hv : satisfies v (global_ext_constraints Σ)) (hE : sat_ctx (gAr rest kn md R) v E Γ) :
 interp (gAr rest kn md R) v E source ≡
 interp (gAr rest kn md (uniform_candidate n (map E variables) R)) v E source.
Proof.
 pose (restricted := uniform_candidate n (map E variables) R).
 have outside := gV_agree (block_base (genv_of rest) kn (arities_decl md)) kn md R restricted.
 have original_sound := uniform_original_staged_sound univs retro kn md rest φ wfbase fresh modeled legal checked R invariant small.
 have restricted_sound := uniform_candidate_staged_sound univs retro kn md rest φ wfbase fresh modeled legal checked R invariant small n (map E variables).
 have valid := (nested_recursive_stage_model univs retro kn md rest wfbase fresh modeled legal checked).1.
 assert (formals : All (no_ind_occ kn) (map tRel variables)).
 { clear. induction variables; cbn; constructor; auto. }
 assert (context_restricted : sat_ctx (gAr rest kn md restricted) v E Γ).
 { exact (uniform_context_agree (gAr rest kn md R) (gAr rest kn md restricted) kn (fun _ _ _ => eqS_refl _) outside v Γ original_context E hE). }
 assert (parameters : forall w, map (interp (gAr rest kn md R) w E) (map tRel variables) = map E variables).
 { intro w. rw map_map. reflexivity. }
 assert (slice : forall w args,
   (gAr rest kn md R).(g_ind) (mkInd kn j) u w
     (map (interp (gAr rest kn md R) w E) (map tRel variables) ++ args) ≡
   (gAr rest kn md restricted).(g_ind) (mkInd kn j) u w
     (map (interp (gAr rest kn md R) w E) (map tRel variables) ++ args)).
 { intros w args. rw parameters. apply uniform_candidate_head. now rw length_map. }
 exact (staged_uniform_interpretation (cf:=cf) (Σ:=Σ) valid hInj hHeads
   (gAr rest kn md R) (gAr rest kn md restricted) original_sound.2 restricted_sound.2
   (mkInd kn j) u n (fun _ _ _ => eqS_refl _) outside
   (map tRel variables) Γ source abstraction T typed v E hv hE context_restricted (slice v)).
Qed.
Theorem staged_checked_observation_locality j u n variables Γ source s
 (abstraction : staged_uniform_source (convSpec0 typing) Σ (mkInd kn j) u n (map tRel variables) Γ source)
 (typed : typing Σ Γ source (tSort s))
 (shape : nested_constructor_telescope (mkInd kn j) source) (count : n = #|variables|)
 (original_context : Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true) Γ)
 v E values result (hv : satisfies v (global_ext_constraints Σ)) (hE : sat_ctx (gAr rest kn md R) v E Γ) :
 nested_constructor_observation (gAr rest kn md R) v E source values result ↔
 nested_constructor_observation (gAr rest kn md (uniform_candidate n (map E variables) R)) v E source values result.
Proof.
 pose (restricted := uniform_candidate n (map E variables) R).
 have outside := gV_agree (block_base (genv_of rest) kn (arities_decl md)) kn md R restricted.
 have original_sound := uniform_original_staged_sound univs retro kn md rest φ wfbase fresh modeled legal checked R invariant small.
 have restricted_sound := uniform_candidate_staged_sound univs retro kn md rest φ wfbase fresh modeled legal checked R invariant small n (map E variables).
 have valid := (nested_recursive_stage_model univs retro kn md rest wfbase fresh modeled legal checked).1.
 assert (formals : All (no_ind_occ kn) (map tRel variables)).
 { clear. induction variables; cbn; constructor; auto. }
 assert (context_restricted : sat_ctx (gAr rest kn md restricted) v E Γ).
 { exact (uniform_context_agree (gAr rest kn md R) (gAr rest kn md restricted) kn (fun _ _ _ => eqS_refl _) outside v Γ original_context E hE). }
 assert (parameters : forall w, map (interp (gAr rest kn md R) w E) (map tRel variables) = map E variables).
 { intro w. rw map_map. reflexivity. }
 assert (slice : forall w args,
   (gAr rest kn md R).(g_ind) (mkInd kn j) u w
     (map (interp (gAr rest kn md R) w E) (map tRel variables) ++ args) ≡
   (gAr rest kn md restricted).(g_ind) (mkInd kn j) u w
     (map (interp (gAr rest kn md R) w E) (map tRel variables) ++ args)).
 { intros w args. rw parameters. apply uniform_candidate_head. now rw length_map. }
 exact (staged_uniform_observation (cf:=cf) (Σ:=Σ) valid hInj hHeads
   (gAr rest kn md R) (gAr rest kn md restricted) original_sound.2 restricted_sound.2
   (mkInd kn j) u n (fun _ _ _ => eqS_refl _) outside
   (map tRel variables) Γ source abstraction s typed shape v E values result hv hE context_restricted (slice v)).
Qed.
End Checked.
End ModelNestedStagedUniformity.
